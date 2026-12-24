"""Binary-horizon version of the estimator in two-futures.tex.

Requires python-flint 0.9.0. The proved precision choices are conservative.
The uncompressed option is useful for small exact comparisons. The small
interpolation stencils in the experiments are diagnostics only.
"""
from dataclasses import dataclass
from functools import lru_cache
from math import comb

from flint import arb, arb_mat, ctx

from sharp_forecast import Mat, Q, leverage, parts


def take(a, rows, cols):
    return Mat(len(rows), len(cols), [a[i, j] for i in rows for j in cols])


def join(a, b):
    k, n = a.nrows(), b.nrows()
    c = Mat(k+n, k+n)
    for mat, offset in ((a, 0), (b, k)):
        for i in range(mat.nrows()):
            for j in range(mat.nrows()):
                c[i+offset, j+offset] = mat[i, j]
    return c


def schur(a, side, scale=0):
    """Keep the two ends. Use enclosures only when they certify rounding."""
    t = a.nrows()
    if t <= 2*side:
        return dyadic(a, scale)
    keep = [*range(side), *range(t-side, t)]
    inside = range(side, t-side)
    u = take(a, inside, keep)
    v = take(a, keep, inside)
    boundary = take(a, keep, keep)
    interior = take(a, inside, inside)
    if scale:
        # A dense exact inverse can have much longer denominators than
        # needed here. Verify every rounded entry or redo the whole solve.
        with ctx.workprec(scale.bit_length()+96):
            try:
                enclosure = arb_mat(boundary)-arb_mat(v)*arb_mat(interior).solve(arb_mat(u))
                row = []
                for t in (enclosure*scale).entries():
                    if not t.is_finite():
                        break
                    q = (t+arb("0.5")).floor().unique_fmpz()
                    if q is None or not abs(t-q) < arb("0.5"):
                        break
                    row.append(Q(q, scale))
                else:
                    return Mat(len(keep), len(keep), row)
            except ZeroDivisionError:
                pass
    return dyadic(boundary - v*interior.solve(u), scale)


def lagrange(x, n):
    """Interpolate on -n,...,n at x using exact rationals."""
    if x == 0:
        return [Q(int(i == n)) for i in range(2*n+1)]
    v = Q(1)
    den = 1
    for j in range(-n, n+1):
        v *= x-j
    for j in range(1, 2*n+1):
        den *= j
    return [v/(x-j)*Q((-1)**(n-j)*comb(2*n, n+j), den) for j in range(-n, n+1)]


def cumulative(d):
    """sum U_d(k,i) for k=0,...,a, evaluated without walking the dates."""
    coefs = []
    for i in range(d):
        v = [leverage(d, k, i) for k in range(d)]
        row = []
        while v:
            row.append(v[0])
            v = [y-x for x, y in zip(v, v[1:])]
        coefs.append(row)

    def at(a):
        return [sum(c*comb(a+1, j+1) for j, c in enumerate(row)) for row in coefs]
    return at


@dataclass(frozen=True)
class Precision:
    p: int
    spacing: int
    mass: Q
    scale: int


def precision(y, e, t, bits=None):
    """A sufficient odd stencil size, floor mass and dyadic rounding grid."""
    m = len(y)//2
    ratio = max((x*x+z*z)/(r*r) for (x, z), r in zip(y[m:], e[m:]))
    goal = 1/(512*(1+ratio))
    if bits is not None:
        goal = min(goal, Q(1, 1 << (bits+4)))
    p = 3
    height = 2*t.bit_length()+4
    while (32*p)**height > (1 << p)*goal:
        p += 2
    umax = max(leverage(m, t-1, i) for i in range(m))
    mass = goal*min(e)/(t*t*umax)
    bits = p+int((16*m/mass).ceil()).bit_length()
    return Precision(p, 64, mass, 1 << bits)


def dyadic(a, scale):
    if not scale:
        return a
    return Mat(a.nrows(), a.ncols(), [Q((v*scale).round(), scale) for v in a.entries()])


def nodes(start, length, t, m, spec):
    """Either use this start or interpolate from an aligned grid."""
    if not spec.p:
        return None
    n = spec.p//2
    rho = min(start, t-start-length)
    ratio = rho//(length*(n+1)*spec.spacing*m)
    if ratio < 2:
        return None
    h = length << (ratio.bit_length()-1)
    center = h*((start+h//2)//h)
    if start == center:
        return None
    a = center-n*h
    assert a >= 0 and center+n*h+length <= t
    return range(a, center+(n+1)*h, h), lagrange(Q(start-center, h), n)


def solve(readings, errors, horizon, *, prefix=False, bits=None, uncompressed=False, trial=None):
    """Return (complex estimate as a pair, sharp allowance, work counts).

    horizon is the last absolute index, starting at 0. For prefix=True
    forecast the sum starting at the first unobserved index. Default uses
    the proved binary algorithm. bits=B also bounds the distance from the
    center by 2**(-B) times the allowance on compatible data.
    uncompressed=True gives the exact rational
    center. trial=(p,spacing) experiments with other choices, WITHOUT
    the error guarantee. Use odd p and spacing >= 2.
    """
    y, e = [parts(z) for z in readings], list(map(Q, errors))
    d = len(y)
    if not d or d % 2 or d != len(e) or min(e) <= 0 or horizon < d:
        raise ValueError("need 2m readings, positive allowances and n >= 2m")
    if bits is not None and (bits < 1 or trial is not None):
        raise ValueError("use positive bits only with a certified calculation")
    m = d//2
    size = 4*m
    t = horizon-d+1
    last = t-1
    reach = 2 if prefix else 1
    if trial is not None:
        p, spacing = trial
        if uncompressed or p < 3 or not p % 2 or spacing < 2:
            raise ValueError("invalid trial")
        # Keep small diagnostics fast. No worst-case claim at this precision.
        spec = Precision(p, spacing, Q(0), 1 << 192)
    elif uncompressed:
        spec = Precision(0, 0, Q(0), 0)
    else:
        spec = precision(y, e, t, bits)

    def weight(r, k):
        if prefix:
            return cumulative(r)(k)
        return [leverage(r, k, i) for i in range(r)]

    price = sum(a*b for a, b in zip(e, weight(d, last)))
    sums = cumulative(m)

    @lru_cache(maxsize=512)
    def diag(k):
        r = last-k
        if prefix:
            g = sums(r)
            h = sums(r-1)
            h[-1] += 1
        else:
            g = weight(m, r)
            h = weight(m, r-1) if r else [0]*(m-1)+[1]
        out = [sum(e[i+j]*g[j]+e[i+j+1]*h[j] for j in range(m))
               /leverage(m, k, i) for i in range(m)]
        return out+out

    # Real coordinates at each site are Re X, Im X, Re Z, Im Z.
    # Insert the skew part and its negative transpose at once.
    def connect(mat, source, dest, shift):
        for i in range(m):
            for j in range(m):
                x, z = y[i+j]
                u, v = y[i+j+1]
                if shift == 0:
                    a, b = -x, -z
                elif shift == 1:
                    a, b = (x+u, z+v) if prefix else (u, v)
                else:
                    a, b = -u, -v
                ix, jx = size*dest+2*m+i, size*source+j
                for l, f, val in ((ix, jx, a), (ix+m, jx+m, a),
                                  (ix+m, jx, b), (ix, jx+m, -b)):
                    mat[l, f] += val
                    mat[f, l] -= val

    def atom(k):
        mat = Mat(size, size)
        connect(mat, 0, 0, 0)
        loads = [0]*size if prefix else diag(k)+diag(last-k)
        for i, v in enumerate(loads):
            mat[i, i] = v+spec.mass
        return mat

    stats = dict(steps=0, atoms=0, joins=0, interpolations=0, p=spec.p,
                 round_bits=max(0, spec.scale.bit_length()-1))

    def merge(left, right, k):
        """k is the first date of the right child, relative to time d."""
        stats["joins"] += 1
        mat = join(left, right)
        r = left.nrows()//size
        s = right.nrows()//size
        connect(mat, r-1, r, 1)
        if prefix:
            if r >= 2:
                connect(mat, r-2, r, 2)
            if s >= 2:
                connect(mat, r-1, r+1, 2)
            for i, v in enumerate(diag(k)+diag(t-k)):
                j, l = (r-1)*size+i, r*size+i
                mat[j, j] += v
                mat[l, l] += v
                mat[j, l] -= v
                mat[l, j] -= v
        return schur(mat, reach*size, spec.scale)

    def query(k, length):
        # Here D_k = e[0]+e[1] at every date, including both ends.
        if m == 1 and not prefix:
            return step(0, length)
        plan = nodes(k, length, t, m, spec)
        if plan is None:
            return step(k, length)
        stats["interpolations"] += 1
        points, w = plan
        out = None
        for j, v in zip(points, w):
            yj = step(j, length)*v
            out = yj if out is None else out+yj
        return dyadic(out, spec.scale)

    @lru_cache(maxsize=None)
    def step(k, length):
        stats["steps"] += 1
        if length == 1:
            stats["atoms"] += 1
            return dyadic(atom(k), spec.scale)
        h = length//2
        return merge(query(k, h), query(k+h, h), k+h)

    # Split into disjoint aligned dyadic intervals. Add exterior loads last.
    out = None
    k = 0
    for j in reversed(range(t.bit_length())):
        h = 1 << j
        if t & h:
            piece = query(k, h)
            out = piece if out is None else merge(out, piece, k)
            k += h
    step.cache_clear()
    mat = Mat(out)
    final = mat.nrows()-size
    if prefix:
        for i, v in enumerate(diag(0)):
            mat[i, i] += v
            q = final+2*m+i
            mat[q, q] += v
    b = Mat(mat.nrows(), 1)
    for i, (x, z) in enumerate(y[m:]):
        b[2*m+i, 0] = -x
        b[3*m+i, 0] = -z
    sol = mat.solve(b)
    real, imag = Q(0), Q(0)
    for i, (x, z) in enumerate(y[m:]):
        u, v = sol[final+i, 0], sol[final+m+i, 0]
        real += x*u-z*v
        imag += x*v+z*u
    return (real, imag), price, stats


def interval(order, readings, errors, n, *, point=False, bits=None):
    """Use a longer block to estimate the sum from L to n (or just date n).

    The reported allowance is a proved upper bound. It is minimax for
    L=2*order, and may be improvable when L is larger.
    """
    y, e = list(readings), list(errors)
    length, d = len(y), 2*order
    if d < 2 or length < d or n < length or length != len(e) or min(map(Q, e)) <= 0:
        raise ValueError("need n >= L >= 2m >= 2 and one positive error per sample")
    stride = length//d
    starts = [length+(n-length) % stride] if point else range(length, min(n+1, length+stride))
    real, imag, price = Q(0), Q(0), Q(0)
    for start in starts:
        indices = range(start-d*stride, start, stride)
        target = d+(n-start)//stride
        (a, b), cost, _ = solve([y[i] for i in indices], [e[i] for i in indices],
                                target, prefix=not point, bits=bits)
        real += a
        imag += b
        price += cost
    return (real, imag), price
