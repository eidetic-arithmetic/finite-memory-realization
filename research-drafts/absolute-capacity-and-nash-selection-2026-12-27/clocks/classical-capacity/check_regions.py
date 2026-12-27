"""Exact finite tests for prices.tex, switch.tex and ceilings.tex.

Use a small additive middle mode. The general compiler and asymptotic
bounds are proved in the text. The entropy comparisons use integers.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_absolute import volume, conditional


def subwords():
    checked = 0
    for subset in range(1, 1 << 12):
        law = [(v, u) for v in range(4) for u in range(3)
               if subset & (1 << (3 * v + u))]
        n = len(law)
        deficit = 4 ** n / volume([v for v, _ in law])
        for c, z in product(range(2), repeat=2):
            vc = [(v >> c) & 1 for v, _ in law]
            other = [(v >> (1 - c)) & 1 for v, _ in law]
            uz = [(u >> z) & 1 for _, u in law]
            chi = 2 ** n / volume(vc)
            loss = 2 ** n / volume(uz)
            d1 = 2 ** n / conditional(other, uz)
            e = conditional(vc, uz)
            assert loss <= chi * e
            assert deficit <= d1 * e * chi
            checked += 1
    print("subword entropy inequalities", checked)


def evaluate(first, second, schedule=None):
    a, b, public, guard = [], [], [], []
    for i, ((guess, data, w), (j, index, bit)) in enumerate(zip(first, second, strict=True)):
        mode = j if schedule is None else schedule[i]
        public.append(index)
        guard.append(w if guess == j else 0)
        if mode == 0:
            a.append(0)
            b.append(bit)
        elif mode == 1:
            a.append(data & 3)
            b.append((data & 1) ^ bit)
        else:
            a.append(data)
            b.append((data >> index) & 1)
    return tuple(a), tuple(b), tuple(public), tuple(guard)


def schedules():
    # R=8, 1/2 <= s <= 3.  B is binary, t=3, log |A|=8.
    # The middle bit is masked by one of the two first data bits.
    # Its two corners (2,3) and (1,4) are attained with zero error.
    p = 104
    assert F(1, 2) * (p // 2 - 1) > 3 * 8 + 1
    rng = Random(83194)
    changed = checks = 0
    for n in range(1, 5):
        for case in range(120):
            seed = [rng.randrange(3) for _ in range(n)]

            def mode(k):
                return seed[k] if rng.randrange(4) < case % 5 else rng.randrange(3)

            left = [tuple((mode(k), rng.randrange(256), rng.randrange(1 << p))
                          for k in range(n)) for _ in range(rng.randrange(2, 10))]
            right = [tuple((mode(k), rng.randrange(8), rng.randrange(2))
                           for k in range(n)) for _ in range(rng.randrange(2, 10))]
            fixed = tuple(Counter(x[k][0] for x in left).most_common(1)[0][0]
                          for k in range(n))
            pairs = list(product(left, right))
            size = len(pairs)
            y = [word for _, word in pairs]
            actual = [evaluate(x, w) for x, w in pairs]
            base = [evaluate(x, w, fixed) for x, w in pairs]
            m = sum(j != r for w in y for (j, _, _), r in zip(w, fixed, strict=True))
            changed += m
            ga = conditional([o[3] for o in actual], y)
            assert ga <= 2 ** (p * n * size - (p // 2 - 1) * m)
            a, b, t = zip(*(o[:3] for o in actual))
            a0, b0, t0 = zip(*(o[:3] for o in base))
            assert t == t0
            h, h0 = conditional(a, y), conditional(a0, y)
            k, k0 = conditional(b, y), conditional(b0, y)
            assert max(h / h0, h0 / h) <= 256 ** m
            assert max(k / k0, k0 / k) <= 2 ** m
            pub = volume(t)
            for r, d in ((1, 2), (2, 3), (1, 1), (5, 4), (3, 1)):
                costs = (4 * d, max(r + 4 * d, 2 * r + 3 * d), 8 * r + 3 * d)
                fixed_cost = sum(costs[j] for j in fixed)
                assert h0 ** r * (pub * 2 ** (size * n) / k0) ** d <= 2 ** (size * fixed_cost)
                assert (h * ga) ** r * (pub * 2 ** (size * n) / k) ** d <= (
                    2 ** (size * (fixed_cost + n * r * p)))
                checks += 1
    print("weighted schedules", checks, "changed slots", changed)


def corners():
    checked = 0
    for mode in range(3):
        for w in (0, 1, 2):
            for x in range((1, 4, 256)[mode]):
                for index, bit in product(range(8), range(2 if mode == 0 else 1)):
                    a, b, t, g = evaluate([(mode, x, w)], [(mode, index, bit)])
                    assert (a, g) == ((x,), (w,))
                    assert t == (index,)
                    if mode == 0:
                        assert b == (bit,)
                    checked += 1
    print("exact corner decodings", checked)


def margins():
    count = 0
    for a, u, v, b in [(F(1, 9), F(1, 8), F(8), F(9)),
                       (F(1, 7), F(1, 5), F(1, 3), F(1, 2)),
                       (F(4), F(5), F(6), F(7))]:
        c, e = (a + u) / 2, (v + b) / 2
        gap = min(1 - a / c, u / c - 1, 1 - v / e, b / e - 1)
        for radius in range(1, 17):
            m = int((b + 1) * (2 * radius + 5) / gap) + 1
            for h, k in product((F(-1), F(0), F(1)), repeat=2):
                low = lambda s: m * (1 - s / c) + s * h
                high = lambda s: m * (s / e - 1) + s * k
                assert low(a) > (1 + a) * radius
                assert high(b) > (1 + b) * radius
                for s in (u, v):
                    assert max(low(s), high(s)) < -(1 + s) * radius
                count += 1
    print("strict margins including extreme rounding errors", count)


def ceilings():
    signed = 0
    for q in range(2, 100):
        for j in range(-q, 1):
            size = q + 1 + j
            tangent = (q + 1) * F(q + 1, q) ** j
            assert size <= tangent
            assert (size == tangent) == (j in (-1, 0))
            signed += 1

    # Check all support bounds on small polygons with prescribed endpoints.
    hulls = comparisons = 0
    for u, v in product(range(1, 7), repeat=2):
        for x, y in product(range(1, 7), repeat=2):
            k = ((u, 0), (0, v), (x, y))
            prices = [F(0), F(1, 7), F(7), F(17)]
            prices += [F(z, t) for z, t in product(range(1, 7), repeat=2)]
            for s in prices:
                value = min(s * c + d for c, d in k)
                if s <= F(1, 7):
                    assert value == s * u
                if s >= 7:
                    assert value == v
                # Test the signed calibration with nonintegral second centre.
                c, scale, first = F(20, 3), F(23, 2), 31
                f = [(i / scale, (c - j) / scale) for i, j in k]
                assert all(0 <= i <= 1 and 0 <= j <= 1 for i, j in f)
                rates = [(first - scale * i, first - c + scale * j) for i, j in f]
                assert max(s * i + j for i, j in rates) == (1 + s) * first - value
                comparisons += 1
            hulls += 1
    print("signed payments", signed, "normalized polygons", hulls, "supports", comparisons)


if __name__ == "__main__":
    subwords()
    schedules()
    corners()
    margins()
    ceilings()
