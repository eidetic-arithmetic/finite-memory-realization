"""Check the exceptional perturbation through third order by exact arithmetic.

All conjugate choices of the root t are tested together by working modulo H(t).
The output tested is the connected probability multiplied by m^j, common to
the two sources. Terms through cubic order therefore check the same equalities.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import prod

from ports_check import moments


def solve(matrix):
    """Gauss-Jordan solve on an augmented nonsingular rational matrix."""
    rows = [list(row) for row in matrix]
    for j in range(len(rows)):
        i = next(k for k in range(j, len(rows)) if rows[k][j])
        rows[j], rows[i] = rows[i], rows[j]
        pivot = rows[j][j]
        rows[j] = [x/pivot for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j:
                rows[i] = [x-row[j]*y for x, y in zip(row, rows[j])]
    return [row[-1] for row in rows]


def recurrence(points, den, degree):
    """Monic orthogonal polynomial for rational discrete masses 1/den_i^2."""
    mu = [sum(x**k/d**2 for x, d in zip(points, den)) for k in range(2*degree)]
    h = solve([mu[k:k+degree]+[-mu[k+degree]] for k in range(degree)])+[F(1)]
    assert all(sum(c*mu[i+j] for i, c in enumerate(h)) == 0 for j in range(degree))
    return h


class Ring:
    def __init__(self, h):
        self.h = h
        self.n = len(h)-1
        self.zero = (F(0),)*self.n
        self.one = (F(1),)+self.zero[1:]

    @staticmethod
    def add(*args):
        return tuple(map(sum, zip(*args, strict=True)))

    @staticmethod
    def scale(s, x):
        return tuple(s*t for t in x)

    def mul(self, x, y):
        coeff = [F(0)]*(2*self.n-1)
        for i, u in enumerate(x):
            if u:
                for j, v in enumerate(y):
                    if v:
                        coeff[i+j] += u*v
        for k in range(len(coeff)-1, self.n-1, -1):
            for i, c in enumerate(self.h[:-1]):
                coeff[k-self.n+i] -= coeff[k]*c
        return tuple(coeff[:self.n])

    def series(self, a, b):
        return tuple(self.add(*(self.mul(a[i], b[k-i]) for i in range(k+1)))
                     for k in range(4))


def perturbation(p):
    r = p-1
    m = 2*r
    points = [F(1, 4)+F(i*i, 2*m*m) for i in range(1, m+1)]
    den = [prod(x-y for y in points if y != x) for x in points]
    h = recurrence(points, den, r-1)
    ring = Ring(h)
    add, mul, scale = ring.add, ring.mul, ring.scale
    one, zero = ring.one, ring.zero
    t = (F(0), F(1))+zero[2:]

    def divided(x, derivative):
        # Coefficients in t of (H(x)-H(t))/(x-t), or its x derivative.
        def power(k):
            return (k*x**(k-1) if k else F(0)) if derivative else x**k
        return tuple(sum(h[k]*power(k-1-j) for k in range(j+1, r)) for j in range(r-1))

    vectors = [scale(1/d, divided(x, False)) for x, d in zip(points, den)]
    variance = add(*(mul(v, v) for v in vectors))
    assert variance != zero
    move = scale(F(m-3, m), variance)
    laws = []
    for x, d, v in zip(points, den, vectors):
        drift = scale(1/d, move)
        # Derivative of R/P' at x times the drift of this root.
        slope = add(scale(1/d, divided(x, True)),
                    scale(-2*sum(1/(x-y) for y in points if x != y), v))
        w = add(scale(x/d, one), scale(-1/d, t))
        power = (one, zero, zero, zero)
        row = []
        for k in range(p+1):
            value = list(power)
            if 2 <= k <= r:
                value[2] = add(value[2], scale(-(k-1)*x**(k-2), mul(variance, w)))
            if k == r:
                value[1], value[3] = v, mul(slope, drift)
            row.append(tuple(value))
            power = ring.series(power, (scale(x, one), zero, drift, zero))
        laws.append(row)
    return ring, laws


def test(p):
    ring, laws = perturbation(p)
    zero, one = ring.zero, ring.one
    r = p-1

    @lru_cache(None)
    def product_at(i, orders):
        if not orders:
            return one, zero, zero, zero
        return ring.series(product_at(i, orders[:-1]), laws[i][orders[-1]])

    @lru_cache(None)
    def discrepancy(orders):
        products = [product_at(i, orders) for i in range(len(laws))]
        return tuple(ring.add(*(v[j] for v in products)) for j in range(1, 4))

    count = 0
    for cost, labels in moments(p, 1, 2*r+3):
        orders = tuple(len(a) for a in labels if a)
        assert discrepancy(orders) == (zero,)*3, (p, cost, orders)
        count += 1
    # The very next budget detects a nonzero coefficient of epsilon.
    assert discrepancy((2, r-1, r))[0] == one
    print("ports", p, "classes", 2*r, "patterns", count,
          "first derivative at", 2*r+4, "=", 1, "before the weight factor")
    return count


if __name__ == "__main__":
    print("total", sum(test(p) for p in range(4, 9)))
