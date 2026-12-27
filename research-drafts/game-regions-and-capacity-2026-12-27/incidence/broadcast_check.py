#!/usr/bin/env python3
"""Exact finite checks for broadcast.tex."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


def entropy_factor(records, columns):
    # The exponential of the sample size times the empirical entropy.
    counts = Counter(tuple(r[k] for k in columns) for r in records)
    size = len(records)
    return F(size**size, prod(n**n for n in counts.values()))


def affine(payload, coefficient, bit):
    # Both bits embed in the prime field of GF(4).
    return payload ^ (coefficient if bit else 0)


def affine_tests():
    for p, q in product(range(4), repeat=2):
        assert sum(affine(p, t, 1) == affine(q, t, 0)
                   for t in range(4)) == 1
    for law in product(range(3), repeat=8):
        if sum(law) == 0:
            continue
        sample = [(x // 4, x % 4) for x, n in enumerate(law) for _ in range(n)]
        raw = entropy_factor(sample, [0])
        left = prod(entropy_factor([(affine(p, t, z),) for z, p in sample], [0])
                    for t in range(4))
        assert left * F(3, 2)**(4 * len(sample)) >= raw**4


def block_tests():
    # Two jointly encoded letters. Each trial has an independent uniform
    # coefficient per encrypted slot. Public and hidden masks select
    # one of the two entries, without using the coefficients.
    words = list(product(range(2), repeat=2))
    for shift in range(3):
        records = []
        for i, j in product(words, repeat=2):
            y = (i[0] ^ j[0], i[1] ^ (j[1] & i[0]))
            z = (j[0] ^ i[1], j[1] ^ i[0] ^ (i[1] & j[0]))
            t = j[1] ^ i[1]
            hidden = j[0] & (i[0] ^ (shift & 1))
            e = y[hidden ^ t]
            q = z[hidden]
            p1 = (j[0] + 2*i[0], i[0] + 2*i[1])
            p2 = (i[1] + 2*j[1] + shift) % 4
            for a, b, c in product(range(4), repeat=3):
                r1 = (a, b, y, affine(p1[0], a, z[0]), affine(p1[1], b, z[1]))
                r2 = (c, t, q, affine(p2, c, e))
                records.append(dict(i=i, j=j, y=y, x=(y, z), t=t, h=hidden,
                                    e=e, q=q, A=r1, B=r2))
        def h(names):
            return entropy_factor(records, names)
        def cond(left, right):
            return h(left+right) / h(right)
        def mutual(left, right):
            return h(left) / cond(left, right)
        n = len(records)
        first, second = mutual('i', 'A'), mutual('j', 'B')
        p1, p2 = 2**(4*n), 2**(2*n)
        e1, e2 = F(3, 2)**(2*n), F(3, 2)**n
        assert first <= h('y') * p1 * e1 / cond('x', 'i')
        assert mutual('j', 'x') <= cond('x', 'i')
        for a, b in [(1, 1), (3, 2)]:
            residual = first**a * second**b / (h('y') * p1 * e1)**a
            assert residual <= (2**n * p2 * e2 * h('th') / cond('e', 'q'))**b
            assert residual <= (p2 * cond('th', 'x'))**b


def decoding_tests():
    action = (1, 2, 0)
    color = (2, 0, 1)
    tags = range(3)
    for s0 in product(tags, repeat=3):
        for s1 in product(tags, repeat=3):
            t = [(a+b) % 3 for a, b in zip(s0, s1)]
            y = {(i, x): (i, x) for i in tags for x in tags}
            z = {(i, x): y[action[i], x] for i in tags for x in tags}
            assert Counter(y[i, t[i]] for i in tags) == Counter(
                z[i, t[action[i]]] for i in tags)
            for j in range(3):
                public = (s0, s1, s0)[j]
                v = {}
                for i in tags:
                    k = action[i]
                    for x in tags:
                        v[k, x] = y[i, (x + (j == 2)*color[k]) % 3]
                for i in tags:
                    k = action[i]
                    hidden = (s0[k], s1[k], (s0[k]+color[k]) % 3)[j]
                    assert v[k, public[k]] == y[i, hidden]
    for bit, p, t in product(range(2), range(4), range(4)):
        assert affine(affine(p, t, bit), t, bit) == p


if __name__ == '__main__':
    affine_tests()
    block_tests()
    decoding_tests()
    print("broadcast: exact checks passed")
