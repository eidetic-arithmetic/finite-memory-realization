"""Exact finite arithmetic for the unicast construction with finite witnesses."""
from fractions import Fraction as F
from itertools import product
from math import lcm, prod
from random import Random

from check_recursive import subsets


def integer_sizes():
    # Work in alphabet sizes, omitting unrestricted common powers of two.
    rng = Random(5821593)
    tests = 0
    for _ in range(60):
        users = rng.randint(2, 8)
        k = [rng.randint(2, 233) for _ in range(3)]
        t = 2 ** rng.randrange(1, 9)
        d = rng.randint(255, 1024)
        delta = F(t * d, k[1])
        b = rng.randint(1, 7)
        h = b * users + rng.randint(1, 6)
        # A smaller array index suffices to test divisibility.
        radix = 2 ** rng.randint(1, 4)
        entries = radix * h
        old = delta.denominator * 2 ** h
        for r in range(2, users + 1):
            factors = [F(1, old * 2 ** entries), delta / 2 ** (h + entries),
                       F(1, k[1] * 2 ** h * radix), delta / 2 ** h, delta]
            for s in range(2, r + 1):
                for role in (0, 2):
                    factors.append(F(1, k[role] * 2 ** (entries + (s - 1) * b)))
            n = lcm(*(v.denominator for v in factors))
            for v in factors:
                assert (n * v).denominator == 1 and n * v >= 1
                tests += 1
            ceiling = t * radix * n * factors[2] * 2 ** h * d
            assert ceiling == n * delta
            assert n * factors[0] * old * 2 ** entries == n
            old = n * 2 ** rng.randint(1, 8)
    print("exact private alphabet factors", tests)


def lift():
    # Prices with ties exactly at the switch between two nested sets.
    lifts = ties = 0
    for r in range(2, 7):
        b, h = 10, 100 * r
        decay = lambda n: 2 if n == 1 else -(n - 1) * b
        floor = 2 - h
        modes = {s: tuple(decay(len(s)) if i in s else floor for i in range(r))
                 for s in subsets(range(r))}
        for j in range(1, r):
            ratio = F(j * (decay(j) - decay(j + 1)), decay(j + 1) - floor)
            assert 0 < ratio < 1
            for i in range(j, r):
                w = [1] * j + [ratio if a == i else 0 for a in range(j, r)]
                costs = {s: sum(a * c for a, c in zip(w, v, strict=True))
                         for s, v in modes.items()}
                win = [s for s in modes if costs[s] == max(costs.values())]
                u = tuple(range(j))
                assert set(win) == {u, u + (i,)}
                ties += 1
                for p, q in product(range(1, 8), repeat=2):
                    v = [F(p * a + q * c, p + q) for a, c in
                         zip(modes[win[0]], modes[win[1]], strict=True)]
                    assert all(v[a] == floor for a in range(r) if not w[a])
                    assert sum(a * c for a, c in zip(w, v, strict=True)) == max(costs.values())
                    assert all(((p + q) * x).denominator == 1 for x in v)
                    lifts += 1
    print("ties, rational lifts", ties, lifts)


def averaging():
    # Some arrays are unpriced and have an arbitrary biased rational law.
    tests = 0
    for n in range(1, 7):
        for k in range(1, n + 1):
            law = [F(1, 2), F(1, 2)] if k == n else [F(1, 11), F(10, 11)]
            avg = F(0)
            for sample in product(range(2), repeat=n):
                prob = F(1, 2 ** k) * prod(law[j] for j in sample[k:])
                val = F(sum((j + 2) * x for j, x in enumerate(sample[:k])), n)
                avg += prob * val
            assert avg == F(sum(range(2, k + 2)), 2 * n)
            assert (n * 2 ** k * avg).denominator == 1
            tests += 1
    print("conditional mixtures omitting unused arrays", tests)


if __name__ == "__main__":
    integer_sizes()
    lift()
    averaging()
