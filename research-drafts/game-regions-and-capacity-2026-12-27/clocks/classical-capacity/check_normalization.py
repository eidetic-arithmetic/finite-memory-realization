"""Check binary-fibre posterior equality and the normalization arithmetic."""

from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from itertools import permutations, product
from math import prod
from random import Random


def posterior_checks():
    """Exhaust all distinguishable tables for two pairs, two Y and three B."""
    count = 0
    success = 0
    for g in product(permutations(range(3), 2), repeat=4):
        for pa in [(1, 1), (1, 3)]:
            py = (3, 2)
            # Measure the two Y counts in each B column given either D or X.
            bd = [[[0] * 2 for _ in range(4)] for _ in range(3)]
            bx = [[[0] * 2 for _ in range(4)] for _ in range(3)]
            for y, d, a in product(range(2), range(4), range(2)):
                h = (d >> a) & 1
                b = g[2 * a + y][h]
                bd[b][d][y] += pa[a] * py[y]
                bx[b][2 * a + h][y] += pa[a] * py[y]

            def independent(cols):
                for rows in cols:
                    total0, total1 = map(sum, zip(*rows))
                    if any(v0 * total1 != v1 * total0 for v0, v1 in rows):
                        return False
                return True

            count += 1
            if independent(bd):
                assert independent(bx)
                success += 1
    assert 0 < success < count
    print(f"posterior checks passed for {success} equality cases in {count} tests")


def normalization_checks():
    """Test the height isolation, the price formula and pad rounding."""
    rng = Random(27831)
    with localcontext() as ctx:
        ctx.prec = 340
        d, L, beta, q = 5, 2, F(1, 20), F(1, 8)
        ln2 = D(2).ln()

        def decimal(x):
            return D(x.numerator) / x.denominator

        def direction(h, digits):
            p = 2**h
            a = F(1, (h + 1) ** 2)
            t = [F(x, p) for x in [1, *digits]]
            unit = decimal(1 + a * a).ln() / ln2
            u = [decimal(1 + a * a * x).ln() / ln2 / unit for x in t]
            return a, t, u, unit, 1 / D(128 * d * p * p)

        for h in [1, 2, 16, 66, 89]:
            for hp in [h, h + 1]:
                digits = [rng.randrange(2**h) for _ in range(d - 1)]
                dp = digits.copy()
                dp[-1] ^= 1
                _, _, u, _, delta = direction(h, digits)
                _, _, v, _, dp_delta = direction(hp, dp)
                gap = sum((x - y) ** 2 for x, y in zip(u, v)) / (4 * d)
                assert gap > max(delta, dp_delta)
        for h in [66, 72, 80, 91]:
            p = 2**h
            for _ in range(5):
                digits = [rng.randrange(p) for _ in range(d - 1)]
                a, t, u, unit, delta = direction(h, digits)
                z = [rng.randrange(4) for _ in range(d + 1)]
                for b in [0, 1]:
                    ratio = (1 + a * a) ** (z[-1] - L * (d + 1) * b) * prod(
                        (1 + a * a * x) ** zi for x, zi in zip(t, z)
                    )
                    price = (
                        ((1 + q * (1 + beta) * a / (1 + q * a) ** 3) * ratio - 1)
                        * (1 + q * a) ** 3
                        / q
                    )
                    assert price > a
                    score = sum(x * zi for x, zi in zip(u, z)) + z[-1] - L * (d + 1) * b
                    assert abs(decimal(ratio).ln() / ln2 - unit * score) < D("1e-290")
                signal = unit * delta / D(173)
                assert 1 / D(p**3) < signal / 4
                offset = D(2 * h) + D(7) / D(9)
                k = 8 * h
                for j in [0, p**3 - 1, rng.randrange(p**3)]:
                    r = D(j) / D(p**3)
                    size = int(((k + r - offset - 3 * signal / 8) * ln2).exp() + D("0.5"))
                    base = offset + D(size).ln() / ln2 - k
                    for zeta in [r, r + 1 / D(p**3)]:
                        y = (zeta - base) / signal
                        assert D("0.25") < y < D("0.75")
                        assert abs(base + signal * y - zeta) < D("1e-290")
    print("normalization checks passed")


def advice_checks():
    """Dyadic endpoints, clipping, simultaneous stabilization, and exact bit budget."""
    rng = Random(28465)
    tests = 0
    for n, precision in product(range(9), range(1, 13)):
        grid = 1 << precision
        stages = 11
        sums = [0] * stages
        choices = []
        for _ in range(1 << n):
            den = rng.choice([grid, grid * 3, 17])
            estimates = [F(rng.randint(-den, den + 1), den) for _ in range(stages)]
            acc = F(0)
            record = []
            for i, value in enumerate(estimates):
                acc = min(1, max(acc, value))
                scaled = acc * grid
                j = max(0, (scaled.numerator - 1) // scaled.denominator)
                assert F(j, grid) <= acc <= F(j + 1, grid)
                assert j < grid
                record.append(j)
                sums[i] += j
            choices.append(record)
            tests += 1
        shared = sums[-1]
        assert shared < (1 << (n + precision))
        stop = sums.index(shared)
        assert all(row[stop] == row[-1] for row in choices)
    print("Shared prefix choices including exact dyadic cases", tests)


def quantitative_checks():
    """Check posterior norm estimate and the gap constants without floating point."""
    count = 0
    for x, y in product(range(8), repeat=2):
        for u, v, w in product(range(4), repeat=3):
            if not (u + v + w):
                continue
            pi = (u, v, w)
            total = u + v + w

            def centre(bits, pi=pi, total=total):
                return [
                    total * ((bits >> i) & 1) - h * bits.bit_count() for i, h in enumerate(pi)
                ]

            one, two = centre(x), centre(y)
            distance = sum(abs(a - b) for a, b in zip(one, two))
            common = total * (x & y).bit_count()
            assert max(sum(map(abs, row)) for row in (one, two)) <= 2 * (distance + common)
            count += 1
    for m in [1, 2, 3, 4, 11, 128, 2049, 2**1000]:
        d = 1 + (2 * m - 1).bit_length()
        gamma = F(1, 2**22 * m * d * d)
        rho = F(1, 2**24 * m * d**3)
        assert 28**2 * m * gamma < F(1, (64 * d) ** 2)
        t = 1 - gamma / (2 * d)
        assert t + (1 - t) / 2 == 1 - rho
        assert t * (1 - gamma) + (1 - t) * d <= 1 - gamma / 2
    print("Exact posterior norm bounds", count, "and enclosure constants checked")


if __name__ == "__main__":
    posterior_checks()
    normalization_checks()
    advice_checks()
    quantitative_checks()
