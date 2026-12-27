"""Exact geometry of the continuous price and iterated height constructions."""
from fractions import Fraction as F
from itertools import product
from random import Random


def moving():
    count = contacts = 0
    rng = Random(778843)
    grid = [F(j, 32) for j in range(33)]
    for d in (1, 2, 4):
        m = d + 10
        for u, t, z in product(grid, grid, (0, F(1, 32), 1)):
            x = [rng.choice(grid) for _ in range(d)]
            rates = [m - 2 * u - u ** 2 - sum(x) - z, m + 2 * u] + [m + a for a in x]
            assert all(v > 0 for v in rates)
            cost = sum(rates) + t * rates[1]
            top = m * (d + 2 + t) + t ** 2
            assert top - cost == (t - u) ** 2 + z
            assert (top == cost) == (u == t and z == 0)
            contacts += int(top == cost)
            count += 1
    print("moving prices, contacts", count, contacts)


def constraints():
    applied = vacuous = exact = 0
    for a, b, h, s, lo, hi in product((-2, 1, 3), range(-3, 4),
                                      range(1, 7), range(1, 8),
                                      range(7), range(1, 9)):
        if not (lo < s < hi and h <= s):
            continue
        big = 1 + abs(b) + abs(a)
        upper = b + big * F(s - h, s - lo)
        assert b + big * F(s, s - lo) >= max(0, a)
        if h <= lo:
            assert upper >= max(0, a)
            vacuous += 1
        else:
            assert lo < h < hi
            assert upper >= b
            if s == h:
                assert upper == b
                exact += 1
        applied += 1
    print("tilted cuts, vacuous histories, tight heights", applied, vacuous, exact)


def signed():
    rng = Random(74554)
    tests = merged = 0
    for shift in range(2, 41):
        for _ in range(12):
            pairs = []
            for n in range(60):
                bit = (n + 2) ** 2
                pairs.append((bit, -1, rng.randrange(2)))
                pairs.append((bit + shift, 1, rng.randrange(2)))
            tail = sorted(z for z in pairs if z[0] >= (shift + 3) ** 2)
            assert all(y[0] - x[0] >= 2 for x, y in zip(tail, tail[1:]))
            value = sum(F(s * bit, 2 ** n) for n, s, bit in tail)
            for n, s, bit in tail:
                guess = int(s * value * 2 ** n > F(1, 2))
                assert bit == guess
                value -= F(s * guess, 2 ** n)
                tests += 1
            assert value == 0
            merged += 1
    print("signed height differences, power positions", merged, tests)


if __name__ == "__main__":
    moving()
    constraints()
    signed()
