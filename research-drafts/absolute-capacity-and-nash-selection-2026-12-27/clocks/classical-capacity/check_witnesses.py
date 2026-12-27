"""Exact finite checks of terminal counts, payments and designated prices.

These test the bookkeeping, not the c.e. verifier or the asymptotic
claims. A terminal group is represented by its multiplicity.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from random import Random


def residues():
    count = 0
    for n in range(1, 6):
        for q in range(1, 5):
            for labels in product(range(q), repeat=n):
                tally = Counter(labels)
                gap = max(abs(q * tally[i] - n) for i in range(q))
                for perm in permutations(range(n)):
                    bad = sum(labels[j] != (labels[i] + 1) % q
                              for i, j in enumerate(perm))
                    assert gap <= q * q * bad
                    if not bad:
                        assert n % q == 0
                        for p in range(q + 1):
                            assert q * sum(x < p for x in labels) == n * p
                    count += 1
    print("permutation residue checks", count)


def expansion(x, n):
    digits = []
    for _ in range(n):
        digit = min(7, int(8 * x))
        digits.append(digit)
        x = 8 * x - digit
    return digits, x


def branches():
    rng = Random(8912673)
    checked = 0
    for n in range(13):
        for _ in range(40):
            exact = Counter()
            ordinary = Counter()
            heads = Counter()
            digits = Counter()
            finals = Counter()
            expected = 0
            for _ in range(rng.randint(1, 8)):
                level = rng.randint(0, n)
                q = rng.randint(1, level + 1)
                initial = F(rng.randrange(q + 1), q)
                word, tail = expansion(initial, level)
                assert 0 <= tail <= 1 and q % tail.denominator == 0
                copies = rng.randint(1, 7) * q
                mass = copies * 2 ** level
                expected += initial * mass
                for i in range(level + 1):
                    size = mass // 2 ** i
                    heads[i] += size
                    x = expansion(initial, i)[1]
                    ones = size * x
                    assert ones.denominator == 1
                    assert 0 <= ones <= size
                    exact[i] += int(ones)
                    if i == level:
                        finals[i] += int(tail * size)
                    else:
                        ordinary[i] += size
                        digits[i] += word[i] * size
            assert exact[0] == expected
            for i in range(n + 1):
                assert ordinary[i] == 2 * heads[i + 1]
                assert 8 * (exact[i] - finals[i]) == digits[i] + 2 * exact[i + 1]
            checked += 1
    print("mixed terminal forests", checked)


def clipping():
    # In one coordinate compare the clipped dual account at both node types.
    ordinary = terminal = 0
    clip = lambda x: min(2, max(-2, x))
    for t, v, p in product(range(-80, 81), range(-4, 5), range(8)):
        a, price = F(t, 16), F(v, 4)
        b = 8 * a - price * p
        if b >= -2:
            assert price * p + clip(b) <= 8 * clip(a)
            ordinary += 1
        suffix = F(p, 7)
        if price * suffix <= a:
            assert price * suffix <= clip(a)
            terminal += 1
    print("signed ordinary and final estimates", ordinary, terminal)


def contacts():
    points = {}
    stages = 0
    for e in range(28):
        x = F(1, 2 ** (e + 3))
        radius = x / 8
        bump = F(1, 2 ** (e + 8) ** 2)
        base = F(3, 4) - x - x * x
        assert base.denominator <= 2 ** (2 * e + 6)
        assert (x / 2 + radius / 2) < x - radius
        assert 512 * bump < radius * radius
        alpha = F(0)
        for t in range(1, 68):
            if t == 1 or (t + e) % 7 == 0:
                alpha += F(1, 2 ** t)
                y = base + bump * alpha
                assert y.denominator == 2 ** ((e + 8) ** 2 + t)
                stages += 1
        points[x] = y
    comparisons = 0
    for x, y in points.items():
        s = 1 + 2 * x
        assert 1 < s < F(3, 2)
        for a, b in points.items():
            assert (s * a + b >= s * x + y) == (a == x)
            comparisons += 1
    print("event denominators", stages, "support comparisons", comparisons)


if __name__ == "__main__":
    residues()
    branches()
    clipping()
    contacts()
