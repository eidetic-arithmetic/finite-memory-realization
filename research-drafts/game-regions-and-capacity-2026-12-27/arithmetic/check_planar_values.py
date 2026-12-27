"""Finite rational tests for planar-values.tex."""
from fractions import Fraction as Q
from itertools import product


def samples():
    for r in range(1, 11):
        for q in range(14, 19):
            yield r, Q(q, 16*2**r)


def track():
    count = 0
    for r, x in samples():
        y = x
        for i in range(25):
            assert abs(y - Q(3, 4)) >= Q(1, 8)
            j = int(y > Q(3, 4))
            assert j == (i >= r)
            assert y == (2**i*x if i <= r else 1)
            y = j + 2*(1-j)*y
            count += 1
    return count


def row():
    count = 0
    for aa, bb in product(range(4), repeat=2):
        a, b = Q(aa, 7), Q(bb, 7)
        for _, x in samples():
            assert -(a-x)*(b-x) == -a*b + x*(a+b) - x*x
            count += 1
    return count


def arcs():
    count = 0
    vals = [(0, Q(3, 4)), (Q(1, 3), 1), (Q(1, 7), Q(1, 7))]
    for B in (3, 9):
        k = 12
        for s in (0, 1):
            points = []
            for r, x in samples():
                intercept = (1+Q(vals[r % 3][s])) / (4*2**(B*r))
                height = k*x*x+intercept
                m, n = height-2*k*x*x, 2*k*x
                points.append((x, m, n, height))
            for (x, m, n, h), (y, p, q, g) in product(points, repeat=2):
                assert h == m+x*n
                assert (h == p+x*q) if x == y else (h > p+x*q)
                count += 1
    return count


if __name__ == "__main__":
    print(f"{track()} track checks, {row()} row checks, {arcs()} supporting pairs.")
