"""Exact algebra and rational enclosures for sech.tex.

All comparisons use fractions. The table encloses t, E(t) (nats), and E'(t)
from independent Fourier series. We also compare the slopes to secants.
Run with Python 3.10+ and no additional packages.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product


def kernel(u):
    """sech(log u)."""
    return 2 * u / (1 + u * u)


def check_identities():
    grid = sorted({F(a, b) for a in range(1, 12) for b in range(1, 12)})
    for u, v in product(grid, repeat=2):
        s = kernel(v)
        y = (u * u - 1) / (u * u + 1)
        assert kernel(u) / (1 - y*y + (y*s)**2) == (
            kernel(u/v) + kernel(u*v)) / (2*s)
    # A truncated symmetric lattice still gives a sum of translates.
    for u, v in product(grid, (F(2), F(7, 3), F(10))):
        for shift in (0, 1):
            sites = [v**j for j in range(-8+shift, 9, 2)]
            k = kernel(u)
            assert sum(k * kernel(z) / (k*k + (1-k*k)*kernel(z)**2)
                       for z in sites) == sum(kernel(u/z) for z in sites)
    # Clear denominators in the rational-function argument, including
    # laws with an atom at zero and laws with an atom at one.
    for S in ((F(0),), (F(1),), (F(1, 3), F(2, 5), F(5, 6)),
              (F(0), F(1, 2), F(1))):
        def numerator(x):
            r = sum(x / (x*x + (1-x*x)*s*s) for s in S) / len(S)
            return 1-r, 1+r
        for x in grid:
            a, b = numerator(x)
            c, d = numerator(-x)
            assert a*c == b*d
            if 0 < x < 1:
                assert abs(a) < b
    print("addition, reflected lattice, rational reciprocity checked")


def check_series():
    # Formal series modulo q^10, ascending coefficients. The spectral
    # parameters are 2 q^j/(1+q^(2j)), j odd. Each occurs twice.
    N = 10

    def times(x, y):
        return [sum(x[j]*y[i-j] for j in range(i+1)) for i in range(N)]

    def quotient(x, y):
        z = []
        for i in range(N):
            z.append(F(x[i] - sum(z[j]*y[i-j] for j in range(i)), y[0]))
        return z

    def root1(x):
        assert x[0] == 1
        z = [F(1)]
        for i in range(1, N):
            z.append(F(x[i] - sum(z[j]*z[i-j] for j in range(1, i)), 2))
        return z

    P, M = [0]*N, [0]*N
    for j in range(1, N, 2):
        s = [0]*N
        for i in range(j, N, 2*j):
            s[i] = 2*(-1)**((i//j-1)//2)
        P = [p+2*b for p, b in zip(P, s)]
        M = [m+2*b for m, b in zip(M, times(s, s))]
    assert P[:5] == [0, 4, 0, 0, 0]
    # Dropping the leading q loses one coefficient of precision.
    t = quotient(M[1:]+[0], P[1:]+[0])
    assert t[:5] == [0, 2, 0, -4, 0]
    rad = [-b for b in times(t, t)]
    rad[0] += 1
    w = root1(rad)
    assert quotient(t, w)[:5] == [0, 2, 0, 0, 0]
    w[0] += 1
    # q(1+sqrt(1-t^2))/t = 1+q^2+O(q^4).
    assert quotient(w, t[1:]+[0])[:4] == [1, 0, 1, 0]
    print("formal small-coherence expansions checked")


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __post_init__(self):
        assert self.lo <= self.hi

    def __add__(self, x):
        x = iv(x)
        return Interval(self.lo+x.lo, self.hi+x.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, x):
        return self+(-x)

    def __mul__(self, x):
        x = iv(x)
        ends = (self.lo*x.lo, self.lo*x.hi, self.hi*x.lo, self.hi*x.hi)
        return Interval(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = iv(x)
        assert x.lo > 0
        return self*Interval(F(1)/x.hi, F(1)/x.lo)

    def strictly_below(self, x):
        return self.hi < iv(x).lo

    def cell(self, digits):
        scale = 10**digits
        floor = self.lo*scale // 1
        assert 0 <= floor and self.hi*scale < floor+1
        return f"{floor//scale}.{floor%scale:0{digits}d}"


def iv(x):
    if isinstance(x, Interval):
        return x
    return Interval(F(x), F(x))


def constants():
    def atan(x):
        value = sum((-1)**n*x**(2*n+1)/(2*n+1) for n in range(60))
        return Interval(value, value+x**121/121)  # alternating series
    pi = 16*atan(F(1, 5))-4*atan(F(1, 239))
    x = F(1, 3)
    value = sum(2*x**(2*n+1)/(2*n+1) for n in range(80))
    log2 = Interval(value, value+2*x**161/(161*(1-x*x)))
    assert pi.cell(18) == "3.141592653589793238"
    assert log2.cell(18) == "0.693147180559945309"
    return pi, log2


def branch(k, sign, pi, log2):
    # b = k log 2. Keep all factors except b and pi rational.
    N = 92
    q = F(1, 2**k)
    u, v, w, z = (F(0),)*4
    for n in range(1, N+1):
        x = q**n
        csch = 2*x/(1-x*x)
        coth = (1+x*x)/(1-x*x)
        u += sign**n * kernel(x)
        v += sign**n * n*csch
        if n % 2:
            w += csch*coth
            z += csch/n
    # Each summand in any of the four series has modulus <= 8 n 2^-n
    # since q <= 1/2. Sum the tail of the differentiated geometric series.
    error = F(8*(N+2), 2**N)
    tail = Interval(-error, error)
    b = k*log2
    aP = pi*(1+2*(u+tail))
    aPt = 2*(1+2*b*(v+tail))
    E = log2/2 + sign*(b*(w+tail)-(z+tail))
    return aPt/aP, E, aP/4


def check_curves():
    pi, log2 = constants()
    critical = iv(2)/pi, log2/2, pi/4
    pairs = {k: [branch(k, s, pi, log2) for s in (-1, 1)]
             for k in (1, 2, 3, 7, 15)}
    rows = [pair[0] for pair in pairs.values()] + [critical] + [
        pair[1] for pair in reversed(pairs.values())]
    for left, right in pairs.values():
        # Exact odd Fourier symmetry between the two branches.
        total = left[1]+right[1]
        assert total.lo <= log2.lo <= log2.hi <= total.hi
    for (t, e, v), (u, f, w) in zip(rows, rows[1:]):
        assert t.strictly_below(u) and e.strictly_below(f)
        secant = (f-e)/(u-t)
        assert v.strictly_below(secant) and secant.strictly_below(w)
    assert 0 < rows[0][0].lo and rows[-1][0].hi < 1
    assert 0 < rows[0][1].lo and rows[-1][1].strictly_below(log2)
    print("Lower endpoints of decimal cells of width 10^-12")
    print(" t               E               E'")
    for row in rows:
        print("  ".join(x.cell(12) for x in row))
    print("series enclosures, duality, strict slope and secant tests passed")


if __name__ == "__main__":
    check_identities()
    check_series()
    check_curves()
