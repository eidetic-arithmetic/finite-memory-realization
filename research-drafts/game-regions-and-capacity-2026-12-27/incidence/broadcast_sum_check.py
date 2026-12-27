#!/usr/bin/env python3
"""Exact finite tests for broadcast-sum.tex."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def sign(mask):
    return (-1)**mask.bit_count()


def three(x, shifts):
    ans = {}
    for i in range(3):
        ans[(7*x) ^ (1 << i)] = F(1, 4) + (-1)**x * shifts[i]
    ans[7*x] = 1 - sum(ans.values())
    return ans


def masks():
    for shifts in product((F(-1, 32), F(0), F(1, 32)), repeat=3):
        law = {}
        for b in (0, 1):
            for a, q in three(b, shifts).items():
                assert q > 0 and (a.bit_count() >= 2) == b
                law[a] = q/2
        assert len(law) == 8 and sum(law.values()) == 1
        for i in range(3):
            assert sum(v for u, v in law.items() if u & (1 << i)) == F(1, 2)+shifts[i]
    ref = Counter()
    for a, b, n in product(range(2), repeat=3):
        weight = (3 if n == 0 else 1)*F(1, 16)
        for outcome in product(*(three(s, (0, 0, 0))
                                 for s in (a, b, a ^ b ^ n))):
            ref[outcome] += weight / 64
    assert len(ref) == 8**3 and min(ref.values()) == F(1, 16*64)
    assert sum(ref.values()) == 1


def noisy_cubic():
    cube = range(4)
    for f in product((-1, 0, 1), repeat=4):
        coefs = [F(sum(f[x]*sign(x & u) for x in cube), 4) for u in cube]
        cubic = sum(F(1, 2)**u.bit_count()*coefs[u]**3 for u in cube)
        direct = sum(F(3**(2-n.bit_count()), 256) * f[x]*f[y]*f[x ^ y ^ n]
                     for x, y, n in product(cube, repeat=3))
        best = max(coefs[1], coefs[2])
        assert direct == cubic
        assert cubic <= coefs[0]**2 + max(best, F(1, 2))/2
        assert 1-best <= 8*(F(1, 2) + coefs[0]**2 - cubic)


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
    return len(basis)


def linear(rows, x):
    return sum((u & x).bit_count() % 2 << i for i, u in enumerate(rows))


def rank_moment():
    cube = range(8)
    mats = list(product((1, 2, 4), repeat=3))
    for j, k in product(mats, repeat=2):
        r = rank([u ^ v for u, v in zip(j, k)])
        assert len(set(j) ^ set(k)) <= 2*r
        def loss(s):
            y = linear(j, s)
            return min((s ^ t).bit_count() + (y ^ linear(k, t)).bit_count()
                       for t in cube)
        assert sum(F(1, 4)**loss(s) for s in cube)/8 <= F(25, 32)**r


def coefficients():
    c = F(7, 8)
    assert min(c, 2*c-1) >= F(1, 2)
    for v, u, shared in product(range(5), repeat=3):
        joint = v + u + shared
        assert joint - c*(v+u) <= shared + F(v+u, 2)
    for q, limit in product((2, 3, 7), range(1, 6)):
        def size(f):
            return (q+1)**(limit+f)*q**(limit-f)
        for f, g in product(range(-limit, limit+1), repeat=2):
            assert size(f)*size(g) == size(0)**2 * F(q+1, q)**(f+g)
            assert size(f)*size(-f) == size(0)**2


if __name__ == "__main__":
    masks()
    noisy_cubic()
    rank_moment()
    coefficients()
    print("broadcast sum exact checks passed")
