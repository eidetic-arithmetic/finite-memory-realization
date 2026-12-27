#!/usr/bin/env python3
"""Exact finite checks for broadcast-region.tex."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations
from math import prod


def parity(x):
    return x.bit_count() & 1


def fourier():
    # Conditional randomized bit rule with independent coins at the three calls.
    for m in (1, 2):
        size = 1 << m
        cube = range(size)
        for f in product((F(-1), F(-1, 3), F(0), F(1, 3), F(1)), repeat=size):
            coefficients = [sum(f[x] * (-1)**parity(u & x)
                                for x in cube) / size for u in cube]
            signed_success = sum(f[x]*f[y]*f[x ^ y]
                                 for x, y in product(cube, repeat=2))/size**2
            assert sum(c**3 for c in coefficients) == signed_success
            failure = (1 - signed_success)/2
            assert (1 - max(coefficients))/2 <= 2 * failure
            if failure < F(1, 2):
                assert (1 - max(coefficients))/2 <= failure
    for u in range(32):
        failures = sum(parity(u & x & y) ^ (parity(u & x) & parity(u & y))
                       for x, y in product(range(32), repeat=2))
        if u.bit_count() <= 1:
            assert failures == 0
        else:
            assert failures >= 32**2 // 4


def rank(rows):
    basis = {}
    for s in rows:
        while s:
            i = s.bit_length()
            if i not in basis:
                basis[i] = s
                break
            s ^= basis[i]
    return len(basis)


def linear(rows, s):
    return sum(parity(u & s) << i for i, u in enumerate(rows))


def support(rows):
    return {i for i in range(len(rows)) if any(u & (1 << i) for u in rows)}


def matrices():
    matrices = list(product((0, 1, 2, 4), repeat=3))
    for j in matrices:
        assert min(sum(a != b for a, b in zip(j, p))
                   for p in permutations((1, 2, 4))) == 3 - len(support(j))
        for k in matrices:
            diff = [u ^ v for u, v in zip(j, k)]
            r = rank(diff)
            assert len(support(j) ^ support(k)) <= 2*r
            moment = sum(F(1, 2)**linear(diff, s).bit_count() for s in range(8))/8
            assert moment <= F(3, 4)**r


def entropy_factor(data):
    """2 raised to empirical entropy times sample count."""
    return F(len(data)**len(data), prod(n**n for n in Counter(data).values()))


def field():
    for p, q in product(range(8), repeat=2):
        assert sum(p == q ^ t for t in range(8)) == 1
    # GF(8) with binary keys. Both symbols may depend on both keys.
    for keys in product(range(4), repeat=4):
        data = [(k, (k + i) % 8, (k ^ i) % 8) for i, k in enumerate(keys)]
        actual = prod(entropy_factor([(p ^ (s if k & 1 else 0),
                                      q ^ (t if k & 2 else 0))
                                     for k, p, q in data])
                      for s, t in product(range(8), repeat=2))
        assert actual >= entropy_factor(keys)**56


def charges():
    c = F(7, 8)
    first = dict(g=-c, a=-1)
    second = dict(g=1, v=-1, z=1, u=-1, e=-c)
    readers = dict(g=1, u=1, z=-2*c)
    for k in "gavzue":
        result = 2*first.get(k, 0) + second.get(k, 0) + F(3, 4)*readers.get(k, 0)
        assert result <= (-F(1, 4) if k in "avze" else 0)
    q = 4
    entries = range(1-q, 2)
    for reward in entries:
        for payload in range(1 << (q + reward)):
            trials = []
            for r in product(*(range(1 if i == reward else 1 << (q+i))
                               for i in entries)):
                trials.append(tuple(payload if i == reward else r[i + q-1]
                                    for i in entries))
            assert all(x[reward + q-1] == payload for x in trials)
            assert len(set(trials))*(1 << (q+reward)) == 1 << sum(q+i for i in entries)


if __name__ == "__main__":
    fourier()
    matrices()
    field()
    charges()
    print("broadcast region exact checks passed")
