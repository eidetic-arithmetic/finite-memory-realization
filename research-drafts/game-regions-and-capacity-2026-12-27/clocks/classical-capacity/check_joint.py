"""Finite tests for section 14. The limiting estimates are proved in joint.tex."""

from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt
from random import Random


def independent(rows, columns):
    pivots = {}
    for row in rows:
        while row:
            q = row.bit_length() - 1
            if q not in pivots:
                pivots[q] = row
                break
            row ^= pivots[q]
    return len(pivots) == columns


def check_matrices():
    """Find a single encoder per type and test every retained schedule."""
    rng = Random(20261227)
    matrices = prior_words = words = tests = 0
    for width in (1, 2):
        for n in range(1, 11):
            margin = isqrt(n - 1) + 1
            for k in range(n + 1):
                columns = max(0, width * k - margin)
                if columns:
                    assert ((2**columns - 1) << margin) <= 2 ** (width * k)
                for _ in range(512):
                    matrix = [rng.getrandbits(columns) for _ in range(width * n)]
                    accepted = []
                    for indices in combinations(range(n), k):
                        rows = [matrix[width * i + j] for i in indices for j in range(width)]
                        if independent(rows, columns):
                            accepted.append(rows)
                    if (len(accepted) << margin) >= comb(n, k) * (2**margin - 1):
                        break
                else:
                    raise RuntimeError((width, n, k))
                matrices += 1
                prior_words += comb(n, k)
                words += len(accepted)
                if columns <= 10:
                    for rows in accepted:
                        outputs = {
                            tuple((row & x).bit_count() % 2 for row in rows)
                            for x in range(2**columns)
                        }
                        assert len(outputs) == 2**columns
                        tests += len(outputs)
    print("matrices", matrices, "schedules", words, "of", prior_words, "decoded words", tests)


def bonus():
    # Check the exact sign of the factored log-partition inequality.
    count = 0
    for q in (Fraction(1, 2), Fraction(1, 4), Fraction(1, 7)):
        b = 10 * q.denominator
        for s in [Fraction(i, 8) for i in range(8, 17)]:
            for p in [Fraction(i, 70) for i in range(71)]:
                expo = 2 * (1 - p) / s
                dominates = (
                    b + 1
                ) ** expo.denominator <= b**expo.denominator * 2**expo.numerator
                if p <= 1 - q / 5:
                    assert dominates
                if p == 1:
                    assert not dominates
                count += 1
    print("exact bonus comparisons", count)


def heights():
    # Toy fixed base and price scale. Retain hundreds of bits beyond the shifts.
    with localcontext() as ctx:
        ctx.prec = 210
        ln2 = D(2).ln()
        root2 = D(2).sqrt()
        b, b0 = 40, 512

        def log(x):
            return D(x).ln() / ln2

        def correction(x):
            z = 1 + x * (root2 - 1)
            return log(1 + x) - log(z) - x * root2 / (2 * z)

        assert b0 * correction(D(1) / 4) > 8
        count = 0
        for h in (72, 96):
            P = 2**h
            Q = P**4
            a2 = 1 / D((h + 1) ** 4)
            M = (h + 1) ** 4 - b
            unit = log(1 + a2)
            r1 = log(1 + D(3) / (M + 3 * b)) / unit
            r2 = 2 * log(1 + D(1) / (M + b)) / unit
            slope2 = 1 - 2 * (1 - a2 * b) * a2 / (unit * (1 + a2))
            assert 1 + Fraction(1, M + b) == 1 + Fraction(1, (h + 1) ** 4)
            assert abs(r2 - 2) < D("1e-200") and D("2.99") < r1 < 3 and slope2 < D("-.38")
            delta = unit / 173
            sig = delta / (256 * 8 * P**2)
            assert 100 / D(P**3) < sig
            N = 2090 * h
            U = 13 * h + 3 * log(M + 3 * b) + delta * (D(".35") * r1 + D(".2"))
            V = 22 * h + 6 * log(M + b) + delta
            P1 = 9 * h + 3 * (log(M + b) - 2 * D(b) / (M + b))
            P1 += D(".15") * delta * slope2
            P2 = V - 2 * P1
            for j, l in product([0, P**3 // 2, P**3 - 1], repeat=2):
                t, u = D(j) / P**3, D(l) / P**3
                low, high = 0, Q // 4
                while high - low > 1:
                    mid = (low + high) // 2
                    if U - P1 - P2 + b0 * correction(D(mid) / Q) < 3 + t - 2 * u:
                        low = mid
                    else:
                        high = mid
                Z = Q + low * (root2 - 1)
                B1, B2 = log(Q + low), 2 * log(Z)
                Bp = log(Z) - low * root2 / (2 * Z)
                x = P1 + b0 * Bp
                y = P2 + b0 * (B2 - 2 * Bp)
                n1 = int(((N + u - x) * ln2).exp() + D(".5"))
                n2 = int(((N + u - sig / 2 - y) * ln2).exp() + D(".5"))
                assert min(n1, n2) >= P**5
                U0 = U + b0 * B1 + log(n1) + log(n2)
                V0 = V + b0 * B2 + 2 * log(n1) + log(n2)
                for i1, i2 in product((0, 1), repeat=2):
                    z = t + D(i1) / P**3
                    w = u + D(i2) / P**3
                    y1 = (2 * N + 3 + z - U0) / sig
                    y2 = (3 * (N + w) - V0) / sig
                    v = (N + w - x - log(n1)) / (delta * slope2)
                    assert all(D(".45") < value < D(".55") for value in (y1, y2))
                    assert abs(v) < D(".01")
                    assert abs(y + log(n2) + sig * y2 - 2 * delta * slope2 * v - (N + w)) < D(
                        "1e-185"
                    )
                    count += 1
        print("high-precision simultaneous calibrations", count)


if __name__ == "__main__":
    bonus()
    check_matrices()
    heights()
