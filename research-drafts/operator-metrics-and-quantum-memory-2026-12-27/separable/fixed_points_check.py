"""Exact finite tests for fixed-points.tex. No floating-point thresholds."""
from fractions import Fraction as F
from itertools import product
from random import Random

from sympy import Matrix, Rational, diag, eye, zeros


def clock():
    # Two partitions and one forbidden pair with the same address reused.
    labels = (eye(2), zeros(2), diag(1, 0), diag(0, 1))
    groups = (((0, 1), 4), ((2, 3), 4), ((1, 2), 5))
    digits = [0, 0]
    for indices, clear in groups:
        for i in indices:
            digits.extend([1] * i + [3] + [2] * i)
        digits.append(clear)
    digits.append(6)
    m, n = len(digits), len(labels)
    suffix = [F(0)] * (m + 1)
    for j in reversed(range(m)):
        suffix[j] = (digits[j] + suffix[j + 1]) / 16
    theta = suffix[0]
    assert 0 < theta < 1 / F(max(m, n))
    for dim in (m, n):
        entries = [((j - 1) % dim) * theta for j in range(dim)]
        for j, x in enumerate(entries):
            assert entries[(j + 1) % dim] - x == theta * (1 - dim * (j == 0))
    pos = 0
    total = zeros(2)
    for j, digit in enumerate(digits):
        tail = 16 * suffix[j] - digit
        assert 0 <= tail <= F(2, 5)
        assert tail + (digit == 6) * theta == suffix[(j + 1) % m]
        at = [labels[(pos - k) % n] for k in range(n)]
        assert at[0] == labels[pos]
        if digit == 3:
            total += at[0]
        if digit == 4:
            assert total == eye(2)
        if digit in (4, 5, 6):
            total = zeros(2)
        assert total**2 == total
        step = (digit == 1) - (digit == 2)
        pos += step
        assert all(at[(k - step) % n] == labels[(pos - k) % n] for k in range(n))
    assert not pos and total == zeros(2)
    for x in (F(3, 17), F(9, 17**2)):
        d = x.denominator
        p = [(j + 1) * x // 1 - j * x // 1 for j in range(d)]
        g = [(j * x) % 1 for j in range(d)]
        assert sum(p) == d * x
        assert all(g[(j + 1) % d] - g[j] == x - p[j] for j in range(d))
    return m


def adjust(rng):
    ncases = 0
    for d in range(1, 35):
        for _ in range(12):
            eig = [F(rng.randrange(51), 50) for _ in range(d)]
            mean = sum(eig) / d
            steps = [x - mean for x in eig]
            value = F(0)
            for _ in range(d):
                assert 0 <= value + mean <= 1
                value += steps.pop(next(i for i, x in enumerate(steps) if x * value <= 0))
            assert value == 0
            ncases += 1
    return ncases


def corners():
    i = eye(2)
    x = Matrix([[0, 1], [1, 0]])
    z = diag(1, -1)
    e = [diag(*(i if j == k else zeros(2) for j in range(3))) for k in range(3)]

    def block(j, k, u):
        t = zeros(6)
        t[2*j:2*j+2, 2*k:2*k+2] = u
        t += t.T
        base = e[j] + e[k]
        a = (base + t) / 2
        b = (base + (3*t + 4*(e[j] - e[k])) / 5) / 2
        assert a**2 == a and b**2 == b
        return t

    for u in (x, z, i):
        for v in (x, z, i):
            tri = (eye(6) + block(0, 1, u) + block(1, 2, v) + block(0, 2, u*v)) / 3
            assert tri**2 == tri and tri.trace() == 2
    base = e[0] + e[1]
    a = (base + block(0, 1, i)) / 2
    for u in (x, z, i, -i):
        b = (base + block(0, 1, u)) / 2
        assert a*b == b*a and (a*b).trace() == ((i+u)/2).trace()

    # A signed row of noncommuting projections with strict padding.
    p, q = (i+x)/2, (i+z)/2
    d = diag(p, q, i, zeros(2), q, p, i, zeros(2))
    plus = Matrix.vstack(*([i]*8))
    minus = Matrix.vstack(*([i]*4 + [-i]*4))
    a, b = plus*plus.T/8, minus*minus.T/8
    assert a*d*b == zeros(16)

    def support(y):
        return y * (y.T*y).inv() * y.T
    g = support(d*minus) + support((eye(16)-d)*minus)
    assert g*g == g and g*b == b and a*g == zeros(16) and g*d == d*g
    assert g.trace() == 4 and (d*g).trace() == 2


def estimates():
    tested = 0
    for x, y, a, b in product(range(7), range(7), range(-5, 6), range(-5, 6)):
        assert (y*a-x*b)**2 + (x*a-y*b)**2 >= (x-y)**2*a*a
        tested += 1
    for x, p in product((F(i, 100) for i in range(101)), range(1, 14)):
        assert (1-x*x)/2 <= 1-x**p <= max(1, F(p, 2))*(1-x*x)
    # A rational projection with nontrivial off-cell blocks.
    weights = diag(25, 16, 9, 4, 1, 0)
    u = Matrix([2, 1, 0, 2, -1, 3])
    q = u*u.T / (u.T*u)[0]
    for groups in ((0, 0, 1, 1, 2, 3), (0, 1, 2, 3, 4, 5), (0, 0, 0, 1, 1, 2)):
        c = Matrix(6, 6, lambda i, j: q[i,j] if groups[i] == groups[j] else 0)
        rounded = zeros(6)
        for g in set(groups):
            v = Matrix([u[i] if groups[i] == g else 0 for i in range(6)])
            if 2*(v.T*v)[0] >= (u.T*u)[0]:
                rounded += v*v.T/(v.T*v)[0]
        assert rounded**2 == rounded
        cost = (weights * (q-c)**2).trace()
        assert cost == (weights * (c-c**2)).trace()
        assert (weights * (c-rounded)**2).trace() <= cost
    return tested


if __name__ == "__main__":
    print(clock(), "clock steps,", adjust(Random(20261227)), "balanced trace adjustments")
    corners()
    print("Corner identities, signed row, spectral bins and", estimates(), "scalar tests passed.")
