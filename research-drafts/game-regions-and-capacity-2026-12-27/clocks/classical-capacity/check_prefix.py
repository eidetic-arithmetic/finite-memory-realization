"""Exact finite checks for the local comparison and prefix accounts.

Run with leancap-run python3 -B check_prefix.py.  These checks test
identities in the proof, without making a finite-size soundness claim.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def prefix(word):
    return sum((Q(d, 4 ** (j + 1)) for j, d in enumerate(word)), Q(0))


def remainder(word, y):
    return min(1, max(0, 4 ** len(word) * (y - prefix(word))))


def check_potential():
    count = 0
    for n in range(1, 7):
        for word in product(range(4), repeat=n):
            parent, d = word[:-1], word[-1]
            # Check both sides of the only discontinuity, both clipping
            # thresholds and representatives beyond the parent interval.
            for offset in (-5, -1, Q(-1, 7), 0, Q(1, 3), 1, 5):
                y = min(1, max(0, prefix(word) + Q(offset) / (4 ** n)))
                left = d + remainder(word, y)
                right = 4 * remainder(parent, y) + 3 * (prefix(word) > y)
                assert left <= right, (word, y)
                count += 1
    return count


def sum_polynomial(values):
    """Sum P(n)/2^n at n>=0 from P(0),...,P(deg(P))."""
    answer = 0
    while values:
        answer += 2 * values[0]
        values = [y - x for x, y in zip(values, values[1:])]
    return answer


def check_space():
    for c, a in product(range(1, 5), range(1, 6)):
        def cost(n):
            return (n + 1) * ((c * (n + 2) ** a) ** 2 + 3)

        bound = sum_polynomial([cost(n) for n in range(2 * a + 2)])
        assert bound > sum(Q(cost(n), 2 ** n) for n in range(90))
        # Independent computation via summing falling factorials.
        # For n>=0, (n+2)^j shifted twice costs
        # 4 sum_n n^j/2^n - 2 for all j>0.
        def moment(j):
            s = [1]
            for _ in range(j):
                s = [0] + [s[k - 1] + (k * s[k] if k < len(s) else 0)
                           for k in range(1, len(s) + 1)]
            from math import factorial
            return sum(2 * factorial(k) * v for k, v in enumerate(s))
        assert bound == 4 * c * c * (moment(2 * a + 1) - moment(2 * a)) + 12


def check_payments():
    rng = Random(1649)
    count = 0
    for h in range(9):
        M = 4 ** h
        for _ in range(50):
            digits = [rng.randrange(4) for _ in range(h + 1)]
            initial = [[0] * 4 for _ in digits]
            total = [[0] * 4 for _ in digits]
            for n, d in enumerate(digits):
                initial[n][d] = M // 2 ** n
                for r in range(n + 1):
                    total[r][d] += initial[n][d] // 2 ** (n - r)
            assert sum(d * t for d, t in enumerate(total[0])) == 4 * M * prefix(digits)
            for edits in (0, 1, 5):
                perturbed = [t[:] for t in total] + [[0] * 4]
                for _ in range(edits):
                    perturbed[rng.randrange(h + 1)][rng.randrange(4)] += rng.randrange(100)
                residual = sum(abs(perturbed[r][d] - initial[r][d]
                                   - Q(perturbed[r + 1][d], 2))
                               for r in range(h + 1) for d in range(4))
                discrepancy = sum(d * (t - u) for d, (t, u)
                                  in enumerate(zip(perturbed[0], total[0])))
                assert abs(discrepancy) <= 3 * residual
                count += 1
    return count


def check_masses():
    """Allow arbitrary branches, missing parents, and forbidden prefixes."""
    rng = Random(1729)
    words = [w for k in range(1, 5) for w in product(range(4), repeat=k)]
    xs = {w: prefix(w) for w in words}
    for _ in range(250):
        y = Q(rng.randrange(257), 256)
        m = {w: rng.randrange(7) for w in words}
        for w in reversed(words):
            m[w] += 2 * sum(m.get(w + (d,), 0) for d in range(4))
            m[w] = max(0, m[w] + rng.randrange(-5, 6))
        residual = sum(abs(m[w] - 2 * sum(m.get(w + (d,), 0)
                                          for d in range(4))) for w in words)
        H, H1 = sum(m.values()), sum(m[(d,)] for d in range(4))
        assert abs(2 * H1 - H) <= residual
        payment = sum(Q(m[w] * w[-1], 2 ** (len(w) - 1)) for w in words)
        excess = sum(Q(m[w], 2 ** (len(w) - 1)) for w in words if xs[w] > y)
        assert payment <= 2 * y * H + 4 * residual + 3 * excess
    return 250


if __name__ == "__main__":
    check_space()
    print("Checked 20 space polynomials,", check_potential(), "prefix inequalities,",
          check_payments(), "payment accounts and", check_masses(), "branched counts")
