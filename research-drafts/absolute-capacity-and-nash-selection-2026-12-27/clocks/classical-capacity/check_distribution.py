"""Exact block tests for the multicast distribution and variable private shifts.

The test core at price s >= 1 has output pair (X xor T, (T, X xor U))
in mode zero, and (0, (T,U)) in mode one, for bits X,T,U.
The active supports are s+1 and 2 on the two modes. All bit fields
below are jointly generated in books so that cross-time dependence and
guess, data and mode correlations are allowed.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log2, prod
from random import Random

from check_absolute import volume, conditional, indicator_volume


def tuple_volume(m, b, p):
    """2^(m f_{p+1}(b/m))."""
    return F(m ** m * p ** b, b ** b * (m - b) ** (m - b))


def draw_y(rng, preferred, q, g, m, p, rare):
    s, j = preferred if rng.random() < rare else (rng.randrange(q), rng.randrange(2))
    others = [a for a in range(q) if a != s]
    active = m - 1 if j else 1
    columns = []
    for a in range(q):
        chosen = set(rng.sample(range(m), active if a == s else 1))
        columns.append(tuple(rng.randint(1, p) if c in chosen else 0 for c in range(m)))
    return (s, j, rng.randrange(2), rng.randrange(2), rng.choice(others),
            rng.choice(others), tuple(rng.randrange(q) for _ in range(g)), tuple(columns))


def read(x, y, a, sizes):
    guess, data, private = x
    s, j, t, u, at, az, guard, columns = y
    active = a == s
    raw = (data ^ t) if active and j == 0 else 0
    personal = private if active and private < sizes[j] else 0
    public = t if active else int(at == a)
    mixed = (u if j else u ^ data) if active else int(az == a)
    bits = tuple(int(v == a and guess == (s, j)) for v in guard)
    return (raw, personal), public, mixed, bits, columns[a]


def blocks():
    rng = Random(1108)
    checks = fixed = changed = 0
    for n, q, m, p, rare in product((2, 3), (4, 5), (3, 4), (2, 19), (0, 0.7, 1)):
        g = 15
        for _ in range(4):
            preferred = [(rng.randrange(q), rng.randrange(2)) for _ in range(n)]
            sizes = (1, 11)
            book_y = [tuple(draw_y(rng, u, q, g, m, p, rare) for u in preferred)
                      for _ in range(4)]
            book_x = [tuple((u if rng.random() < rare else (rng.randrange(q), rng.randrange(2)),
                             rng.randrange(2), rng.randrange(max(sizes))) for u in preferred)
                      for _ in range(4)]
            ref = [Counter(y[i][:2] for y in book_y).most_common(1)[0][0] for i in range(n)]
            words = list(product(book_x, book_y))
            count = len(words)
            xwords, ywords = zip(*words)
            miss = sum(x[i][0] != y[i][:2] for x, y in words for i in range(n))
            changes = sum(ref[i] != y[i][:2] for _, y in words for i in range(n))
            assert changes <= miss
            changed += changes
            first = second = tuples = guard_vol = F(1)
            for a in range(q):
                data = [[read(xx, yy, a, sizes) for xx, yy in zip(x, y, strict=True)]
                        for x, y in words]
                own = [tuple(r[0] for r in row) for row in data]
                first *= volume(own) / conditional(own, xwords)
                guards = [tuple(r[3] for r in row) for row in data]
                guard_vol *= volume(guards)
                for c in range(m):
                    out = [tuple((r[1], r[2], r[3], r[4][c]) for r in row) for row in data]
                    second *= volume(out) / conditional(out, ywords)
                    tuples *= volume([tuple(r[4][c] for r in row) for row in data])
                # Substitute an inactive public bit at a changed position.
                times = [v for v in range(n) if ref[v][0] == a]
                pubs = [tuple(row[v][1] for v in times) for row in data]
                a_hat = [tuple((x[v][1] ^ row[v][1]) if not ref[v][1] else 0
                               for v in times) for (x, _), row in zip(words, data, strict=True)]
                z_hat = [tuple((x[v][1] if not ref[v][1] else 0) ^ y[v][3]
                               for v in times) for x, y in words]
                assert conditional(a_hat, ywords) == conditional(z_hat, ywords)
                assert volume(pubs) <= 2 ** (count * len(times))
                fixed += 1

            bundle = [tuple_volume(m, b, p) * tuple_volume(m, 1, p) ** (q - 1)
                      for b in (1, m - 1)]
            charged = prod(bundle[y[v][1]] for y in ywords for v in range(n))
            assert tuples <= charged * m ** (2 * m * changes)
            check_rate = indicator_volume(q, 2) ** g
            assert guard_vol * (q - 1) ** (g * miss) <= check_rate ** (n * count)
            extras = indicator_volume(q - 1, 2) ** 2 * check_rate
            for w in (1, 2):
                targets = [(2 ** h * sizes[j] ** w * extras) ** m * bundle[j]
                           for j, h in enumerate((w + 1, 2))]
                assert first ** (m * w) * second <= max(targets) ** (n * count)
                checks += 1
    print("block comparisons, substitutions, changed positions", checks, fixed, changed)


def rounding():
    def binary(x):
        return -x * log2(x) - (1 - x) * log2(1 - x)
    cases = 0
    for l, d in product(range(10, 21), (1, 2, 10)):
        q = 2 ** l
        m, shift = q ** 3, 2 * q * (d + 1)

        def v(b):
            return (binary(min(b, m - b) / m) + b / m * shift
                    + (q - 1) * (binary(1 / m) + shift / m))

        assert v(1) < q / 5 and v(m - 1) > q * (d + 1)
        assert (log2(m) + shift) / m < 1 / q
        for t in range(20, 100):
            target = q * d * t / 100
            lo, hi = 1, m - 1
            while hi - lo > 1:
                j = (hi + lo) // 2
                if v(j) < target:
                    lo = j
                else:
                    hi = j
            assert min(target - v(lo), v(hi) - target) < 1 / q
            assert v(lo) <= target <= v(hi)
            cases += 1
    print("private size calibrations", cases)


if __name__ == "__main__":
    blocks()
    rounding()
