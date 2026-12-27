"""Finite arithmetic for silent flags, paired disagreements and exact log ceilings."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from check_absolute import indicator_volume, volume


def banks():
    count = t = 0
    for d in range(3, 18):
        nonzero = (d - 1) ** (d - 1)
        assert indicator_volume(d, nonzero + 1) == d ** d
        for n in range(1, 13):
            for i in range(n + 1):
                # exponent dn times entropy of one copy at p=i/n.
                size = d * n
                lhs = F(size ** size * nonzero ** i, i ** i * (size - i) ** (size - i))
                # The tangent has slope log(d-1) in the flag probability.
                rhs = F(d ** size, (d - 1) ** (d * (n - i)))
                assert lhs <= rhs
                count += 1
        if d <= 4:
            values = [(a, v) for a in range(d) for v in range(1, 1 + nonzero)]
            for j in range(d):
                assert volume([v if a == j else 0 for a, v in values]) == d ** len(values)
                t += 1
    print("log ceiling tangents, full code marginals", count, t)


def laws(k, n):
    for cuts in combinations(range(1, n + k), k - 1):
        yield tuple(F(y - x - 1, n) for x, y in zip((0,) + cuts, cuts + (n + k,), strict=True))


def check(rows, kappa):
    half = F(1, 2)
    users = len(rows)
    zero = F(0)
    total, extra = zero, zero
    winners = []
    for values in zip(*rows, strict=True):
        amounts = []
        for i, p in enumerate(values):
            others = prod(values[:i] + values[i + 1:])
            amount = others * min(1 - kappa * (1 - p), p + kappa / 2)
            event = prod(values) + others * (1 - p) * (1 - kappa if p > half else kappa)
            assert amount <= event
            amounts.append((amount, event, i))
        val, bound, win = max(amounts)
        total += val
        extra += bound
        winners.append(win)
    assert total <= extra <= 1
    paired = 0
    if users == 2:
        p, q = rows
        for a, b in combinations(range(len(p)), 2):
            if winners[a] == winners[b]:
                continue
            if winners[a] == 0:
                a, b = b, a
            s = (1 - kappa if p[b] > half else kappa)
            s += (1 - kappa if q[a] > half else kappa)
            assert s * p[a] * q[b] <= p[a] * q[b] + p[b] * q[a]
            paired += 1
    return paired


def labels():
    rng = Random(50263)
    count = paired = multi = 0
    for k, n in ((2, 36), (3, 8), (4, 5)):
        choices = list(laws(k, n))
        for x, y in product(choices, repeat=2):
            for kappa in (F(1, 99), F(1, 4), F(1, 2)):
                paired += check([x, y], kappa)
                count += 1
        for r in range(3, 8):
            for _ in range(100):
                assert not check(rng.choices(choices, k=r), F(1, 9))
                multi += 1
    print("two-user laws, opposite charges, larger networks", count, paired, multi)


if __name__ == "__main__":
    banks()
    labels()
