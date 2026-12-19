"""Exact checks on a small affine example of the construction.

The one-tile example has a positive mismatch gap. It is not the
universal machine used in the undecidability reduction. All entries
and elimination steps use rational arithmetic from the standard library.
"""

from fractions import Fraction as F
from itertools import product
from math import prod

ZERO, ONE, HALF = F(0), F(1), F(1, 2)
ROOT = F(1, 8)
KAPPA, ALPHA = ROOT**2, ROOT**2 / 100
OFFSET, SLOPE = F(7, 8), F(1, 16)
U = (ZERO,)*9 + (ONE,)
LIM = (ONE, ONE, F(1, 8), F(1, 4))
PAIRS = list(product((F(i, 256) for i in (1, 2, 3)),
                     (F(i, 256) for i in (5, 6, 7))))
GRID = list(product((ONE, HALF, F(1, 4)), repeat=2))
SEEDS = [(x, y, p, q) for x, y in GRID for p, q in PAIRS]
ORDINARY = ['tile', 'A', 'B', 'C', 'D'] + list(range(len(PAIRS)))
LETTERS = ORDINARY + ['R']


def check(h, context):
    if not h:
        raise AssertionError(context)


def plus(*vs):
    return tuple(map(sum, zip(*vs, strict=True)))


def scale(a, v):
    return tuple(a*x for x in v)


def combine(a, vectors):
    """Linear combination of columns."""
    terms = [scale(w, v) for w, v in zip(a, vectors, strict=True) if w]
    return plus(*terms) if terms else (ZERO,)*len(vectors[0])


def unit(n, i):
    return tuple(F(j == i) for j in range(n))


def mass(v):
    return v[0] + KAPPA*(v[1]+v[3]+v[6]+v[8]) + v[9]


def slots(x):
    return tuple((u, u) for u in x)


def moments(box):
    x, y, p, q = ((a+b)/2 for a, b in box)
    xx, yy, pp, qq = map(prod, box)
    return ONE, xx, x*y, yy, p, q, pp, p*q, qq, ZERO


def point(x):
    m = moments(slots(x))
    return scale(1/mass(m), m)


def slack(m, c):
    a, b = OFFSET, SLOPE
    return (m[6]+a*a*m[0]+b*b*m[8]-2*a*m[4]+2*a*b*m[5]-2*b*m[7]
            +m[1]-(1+c)*m[2]+c*m[3])


def weight(i):
    return F(1, 2**32 if i == 'D' else 2**48)


# Affine maps on x, y, p, q. The tile prepends two base-32 digits.
def coeff(i):
    return {
        'tile': ((ZERO, ZERO, F(2, 32), F(5, 32)), (ONE, ONE, F(1, 32), F(1, 32))),
        'A': ((ZERO,)*4, (HALF, ONE, ONE, ONE)),
        'B': ((ZERO,)*4, (ONE, HALF, ONE, ONE)),
    }[i]


def transform(i, box):
    a, b = coeff(i)
    return tuple(tuple(s+t*r for r in pair) for s, t, pair in zip(a, b, box, strict=True))


def letter(i, m, c):
    if i == 'D':
        return m[:9] + ((1+KAPPA)*m[9],)
    if i == 'C' or isinstance(i, int):
        v = point((ONE, ONE, *PAIRS[0 if i == 'C' else i]))
        exposed = slack(m, c) if i == 'C' else m[0]
        return plus(m[:9]+(ZERO,), scale(m[9], v), scale(ALPHA*exposed, U))
    (_, _, a, d), (s, t, b, e) = coeff(i)
    return (m[0], s*s*m[1], s*t*m[2], t*t*m[3], a*m[0]+b*m[4], d*m[0]+e*m[5],
            a*a*m[0]+2*a*b*m[4]+b*b*m[6],
            a*d*m[0]+b*d*m[4]+a*e*m[5]+b*e*m[7],
            d*d*m[0]+2*d*e*m[5]+e*e*m[8], m[9])


BOXES = tuple(product(*[((ZERO, ZERO), (ZERO, u), (u, u)) for u in LIM]))
COLUMNS = tuple(moments(z) for z in BOXES)
MASSES = tuple(map(mass, COLUMNS))
GENERATORS = tuple(scale(1/a, col) for a, col in zip(MASSES, COLUMNS, strict=True)) + (U,)
XI = scale(F(1, 82), plus(*map(point, SEEDS), U))
EXTRA = unit(82, 81)


def distribution(box):
    # Interpolate the two slots independently, then forget their order.
    choices = []
    for (a, b), limit in zip(box, LIM, strict=True):
        a, b = a/limit, b/limit
        check(0 <= a <= 1 and 0 <= b <= 1, "slot outside interval")
        choices.append(((1-a)*(1-b), a*(1-b)+b*(1-a), a*b))
    d = tuple(map(prod, product(*choices)))
    check(sum(d) == 1 and min(d) >= 0, "invalid interpolation")
    return tuple(s*w for s, w in zip(d, MASSES, strict=True)) + (ZERO,)


def decompose(x):
    return scale(1/mass(moments(slots(x))), distribution(slots(x)))


NU = scale(F(1, 82), plus(*map(decompose, SEEDS), EXTRA))
PREP = [decompose((ONE, ONE, p, q)) for p, q in PAIRS]


def lift_column(i, k, c):
    if k == 81:
        if i == 'C' or isinstance(i, int):
            return PREP[0 if i == 'C' else i]
        return scale(1+KAPPA if i == 'D' else ONE, EXTRA)
    if i in ('tile', 'A', 'B'):
        return scale(1/MASSES[k], distribution(transform(i, BOXES[k])))
    m = GENERATORS[k]
    if i == 'D':
        return unit(82, k)
    return plus(unit(82, k), scale(ALPHA*(slack(m, c) if i == 'C' else m[0]), EXTRA))


def classical(c):
    """Verify every hidden column against the corresponding linear map."""
    check(min(NU) > 0 and sum(NU) == 1 and combine(NU, GENERATORS) == XI, "initial law")
    check(all(slack(v, c) > 0 for v in GENERATORS[:-1]), "control coefficients")
    for k, v in enumerate(GENERATORS):
        columns, images = [], []
        for i in ORDINARY:
            col = lift_column(i, k, c)
            y = letter(i, v, c)
            check(min(col) >= 0 and combine(col, GENERATORS) == y, ("lift", c, i, k))
            check(abs(mass(y)-1) <= 4*KAPPA, ("conditional", c, i, k))
            columns.append(scale(weight(i), col))
            images.append(scale(weight(i), y))
        residual = plus(NU, scale(-1, plus(*columns)))
        reset = plus(XI, scale(-1, plus(*images)))
        check(min(residual) > 0 and combine(residual, GENERATORS) == reset, ("residual", c, k))
        check(plus(*columns, residual) == NU, ("rank-one reset", c, k))
    return len(LETTERS)*len(GENERATORS)


# Flatten a six-by-six matrix in row-major order. A real superoperator
# is determined over the complex numbers by its action on the matrix units.
def outer(b):
    return tuple(x*y for x in b for y in b)


def trace(X):
    return sum(X[7*i] for i in range(6))


def lift_point(u):
    R = outer((ONE, *(ROOT*x for x in u), ZERO))
    return scale(1/trace(R), R)


LINE = unit(36, 35)
RHO = scale(F(1, 82), plus(*map(lift_point, SEEDS), LINE))
LIFTS = [lift_point((ONE, ONE, p, q)) for p, q in PAIRS]


def project(X):
    def sym(i, j):
        return (X[6*i+j]+X[6*j+i])/2
    return (X[0], X[7]/KAPPA, sym(1, 2)/KAPPA, X[14]/KAPPA,
            sym(0, 3)/ROOT, sym(0, 4)/ROOT, X[21]/KAPPA,
            sym(3, 4)/KAPPA, X[28]/KAPPA, X[35])


def quantum_unit(i, j, k):
    """Image of E_jk. Cross-block entries are discarded at the start."""
    if (j == 5) != (k == 5):
        return (ZERO,)*36
    if j == 5:
        if i == 'C' or isinstance(i, int):
            return LIFTS[0 if i == 'C' else i]
        return scale(1+KAPPA if i == 'D' else ONE, LINE)
    E = unit(36, 6*j+k)
    if i == 'D':
        return E
    if i == 'C':
        u = (-OFFSET, ZERO, ZERO, 1/ROOT, -SLOPE/ROOT)
        v = (ZERO, 1/ROOT, -1/ROOT, ZERO, ZERO)
        return plus(E, scale(ALPHA*(u[j]*u[k]+v[j]*v[k]), LINE))
    if isinstance(i, int):
        return plus(E, scale(ALPHA*F(j == k == 0), LINE))
    a, b = coeff(i)
    M = [(ONE, *(ROOT*t for t in a), ZERO)] + [scale(t, unit(6, h+1)) for h, t in enumerate(b)]
    return tuple(x*y for x in M[j] for y in M[k])


def psd_rank(A):
    """Exact symmetric elimination. Zero pivots must have a zero remaining row."""
    n = len(A)
    check(all(A[i][j] == A[j][i] for i in range(n) for j in range(n)), "asymmetric")
    T = [list(row) for row in A]
    rank = 0
    for k in range(n):
        a = T[k][k]
        check(a >= 0, ("negative pivot", k))
        if not a:
            check(not any(T[k][k:]), ("singular pivot", k))
            continue
        rank += 1
        for i in range(k+1, n):
            if T[i][k]:
                ratio = T[i][k]/a
                for j in range(k+1, n):
                    T[i][j] -= ratio*T[k][j]
    return rank


def quantum():
    """Verify the six-dimensional lift, including complete positivity of the residual."""
    check(project(RHO) == XI and trace(RHO) == 1, "projected density")
    check(psd_rank([RHO[i:i+6] for i in range(0, 36, 6)]) == 6, "density rank")
    maps = {i: [] for i in LETTERS}
    for j, k in product(range(6), repeat=2):
        E = unit(36, j*6+k)
        v = project(E)
        images, projected = [], []
        for i in ORDINARY:
            q = quantum_unit(i, j, k)
            check(project(q) == letter(i, v, ONE), ("intertwining", i, j, k))
            maps[i].append(q)
            images.append(scale(weight(i), q))
            projected.append(scale(weight(i), letter(i, v, ONE)))
        R = plus(scale(trace(E), RHO), scale(-1, plus(*images)))
        maps['R'].append(R)
        check(project(R) == plus(scale(mass(v), XI), scale(-1, plus(*projected))), "residual lift")
        check(plus(*images, R) == scale(trace(E), RHO), "quantum reset")
    ranks = {}
    for i, columns in maps.items():
        choi = [[columns[6*j+k][6*s+t] for k, t in product(range(6), repeat=2)]
                for j, s in product(range(6), repeat=2)]
        ranks[i] = psd_rank(choi)
    check(ranks['R'] == 36, "residual Choi rank")
    return ranks


# A biased two-state Markov source for the sliding-window experiment.
# The probability of a 1 is 3/5 at stationarity. The two transition
# probabilities of a 1 are 1/2 and 2/3.
CODES = ("000", "010")
L = len(CODES[0])+2
WORDS = {"11"+s+"11": i for i, s in enumerate(CODES)}


def strings(n):
    return map("".join, product("01", repeat=n))


def starts(x):
    return tuple((j, WORDS[x[j:j+L+2]]) for j in range(len(x)-L-1)
                 if x[j:j+L+2] in WORDS)


def joint(events):
    last, q = {}, ONE
    for j, bit in events:
        pi = F(2+bit, 5)
        if j % L in last:
            k, previous = last[j % L]
            delta = (j-k)//L
            pi += (F(previous == bit)-pi)*F(1, 6)**delta
        last[j % L] = j, bit
        q *= pi
    return q


def binary():
    """Compare direct resampling with the density for all short windows."""
    total = 0
    old = {"": ONE}
    for n in range(1, 7):
        direct = {w: ZERO for w in strings(n)}
        density = dict(direct)
        size = n+2*(L-1)
        for x in strings(size):
            total += 1
            ev = starts(x)
            check(all(t-s >= L for (s, _), (t, _) in zip(ev, ev[1:])), "spacing")
            w = x[L-1:L-1+n]
            density[w] += 2**len(ev)*joint(ev)
            for z in product((0, 1), repeat=len(ev)):
                out = list(x)
                chosen = []
                for (j, _), b in zip(ev, z, strict=True):
                    out[j+2:j+L] = CODES[b]
                    chosen.append((j, b))
                transformed = "".join(out)
                check(starts(transformed) == tuple(chosen), "marker invariance")
                direct[transformed[L-1:L-1+n]] += joint(chosen)
        check(density == direct and sum(direct.values()) == 2**size, "density")
        now = {w: a/2**size for w, a in direct.items()}
        for w, pw in old.items():
            check(now[w+"0"]+now[w+"1"] == pw, "consistency")
            check(F(1, 3) <= now[w+"1"]/pw <= F(2, 3), "binary bound")
        old = now
    # Check all fair exterior bits for chains of up to four consecutive codewords.
    edges = tuple(strings(L-1))
    for n in range(1, 5):
        for s in product((0, 1), repeat=n):
            code = "11"+"".join(CODES[i]+"11" for i in s)
            P = joint([(j*L, i) for j, i in enumerate(s)])
            Z = ZERO
            for left, right in product(edges, repeat=2):
                ev = starts(left+code+right)
                check(tuple(i for _, i in ev) == s, "encoded panel")
                Z += 2**len(ev)*joint(ev)
            check(Z/2**(len(code)+2*(L-1)) == F(1, 4)*F(2, 2**L)**n*P, "code identity")
    return total


def fractions():
    """Check the affine prefix including the carried blank for sample inputs."""
    B = 32
    def value(digits):
        return sum(F(d, B**j) for j, d in enumerate(digits, 1))
    a = value([5, 8])+F(2, B**2*(B-1))
    d = (value([5, 11, 5])-F(2, B-1))/B**2
    e = F(1, B**5)
    for n in range(24):
        prefix = [5, 8]+[2]*n+[5, 11, 5]
        for q in (ZERO, F(1, 17), ONE):
            check(value(prefix)+q/B**len(prefix) == a+(d+e*q)/B**n, ("prefix", n, q))


if __name__ == "__main__":
    fractions()
    print("Exact prefix checks:", 24*3)
    print("Classical column comparisons:", classical(ONE)+classical(HALF))
    print("Quantum Choi ranks:", quantum())
    print("Fair windows in the binary experiment:", binary())
    print("All rational checks passed.")
