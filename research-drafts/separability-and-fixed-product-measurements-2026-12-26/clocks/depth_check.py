"""Exact finite checks for depth.tex, standard library only."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod


def norm2(v):
    return sum(x*x for x in v.values())


def matches(x, y):
    """Match first occurrences on one side to last occurrences on the other."""
    for j in sorted(set(x) & set(y)):
        a = [i for i, t in enumerate(x) if t == j]
        b = [i for i, t in reversed(list(enumerate(y))) if t == j]
        for r, s in zip(a, b):
            yield r, s, j


def child_column(index, scale):
    """First column of a scaled rank-one projection in dimension 2 x 2."""
    u = [2, index+1, -index-2, (-1)**index]
    assert 0 <= scale <= 1
    return [scale*u[0]*x/sum(t*t for t in u) for x in u]


def block(x, y, col):
    """S and B' on the all-zero child ket, in one pair of index records."""
    k = len(x)
    summed = defaultdict(F)
    accept = {0: F(1)}
    for a, b, j in matches(x, y):
        updated = defaultdict(F)
        for bit, c in enumerate(col[j]):
            support = ((bit // 2) << a) + ((bit % 2) << (k+b))
            summed[support] += c
            for old, value in accept.items():
                assert old & support == 0
                updated[old | support] += value*((bit == 0)-c)
        accept = updated
    reject = {i: (i == 0) - v for i, v in accept.items()}
    return summed, reject


def trial(weights, k, threshold):
    p = [F(a, sum(weights)) for a in weights]
    col = [child_column(j, F((t <= threshold)*(j+1), j+2)) for j, t in enumerate(p)]
    beta = k*threshold
    m = k*k*sum(t*t*c[0] for t, c in zip(p, col))
    laws = {x: prod(p[j] for j in x) for x in product(range(len(p)), repeat=k)}
    mean = reject = residual = F(0)
    partial = [[defaultdict(F) for _ in range(2)] for _ in range(2)]
    for x, u in laws.items():
        for y, v in laws.items():
            s, b = block(x, y, col)
            mean += u*v*s[0]
            reject += u*v*b[0]
            residual += u*v*sum((s[i]-b[i])**2 for i in b)
            # Contract one side against w. Keep the factor sqrt(probability)
            # for the other side outside, to square it exactly at the end.
            for op, values in enumerate((s, b)):
                for bits, amp in values.items():
                    right, left = divmod(bits, 1 << k)
                    if right == 0:
                        partial[op][0][x, left] += v*amp
                    if left == 0:
                        partial[op][1][y, right] += u*amp
    assert (1-2*beta)*m <= mean <= m
    assert mean-m*m/2 <= reject <= mean
    assert residual <= m*m

    def contraction2(op, side):
        values = partial[op][side]
        return sum(laws[x]*a*a for (x, _), a in values.items())

    for side in (0, 1):
        assert contraction2(0, side) <= beta*m + m*m
        # Square the claim sqrt(norm2) <= 2m + sqrt(beta*m).
        gap = contraction2(1, side)-4*m*m-beta*m
        assert gap <= 0 or gap*gap <= 16*m*m*beta*m
    return len(laws)**2


def check_potential():
    count = 0
    # M=4 and p_j are squares of rationals, including zero.
    for roots in ([1, 1, 1, 1], [1, 2, 2, 0], [1, 2, 4, 2], [2, 3, 6, 0]):
        d = sum(a*a for a in roots)
        den = next(n for n in range(1, d+1) if n*n == d)
        x = [F(a, den) for a in roots]
        for mask in product((0, 1), repeat=4):
            r = [a*b for a, b in zip(x, mask)]
            mass = sum(a*a for a in r)
            for f in product((F(0), F(1, 3), F(3, 4), F(1)), repeat=4):
                total = 4*sum(4*a**4/(1+b)**2 for a, b in zip(r, f))
                denom = sum(a*(1+b)/2 for a, b in zip(r, f))
                assert total*denom**2 >= 4*mass**3
                count += 1
    return count


if __name__ == "__main__":
    records = 0
    for weights in ([1, 1], [2, 1, 5], [0, 2, 2], [2, 1, 1, 1]):
        for k in (1, 2, 3):
            for threshold in (F(1, 4), F(1, 2), F(max(weights), sum(weights))):
                records += trial(weights, k, threshold)
    print("Exact matched index records:", records)
    print("Exact scalar potential tests:", check_potential())
