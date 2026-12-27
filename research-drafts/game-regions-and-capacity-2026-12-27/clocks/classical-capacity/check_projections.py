"""Rational checks of the many-user completion and subset construction."""

from fractions import Fraction as F
from itertools import combinations, product
from math import lcm


def cost(x, w):
    return sum(a * b for a, b in zip(x, w, strict=True))


def caps():
    full, lost, truncated = 0, 0, 0
    for r, bound in product(range(2, 7), (1, 2, 3, 8)):
        radius, beta = 5, F(33, 2)
        c = 4 * r * bound ** 2
        b = 4 * (c + 1)
        u = int(c * beta + 1)
        assert c * beta < u < (c + 1) * beta
        corners = [tuple(u if i == j else 0 for i in range(r)) for j in range(r)]
        lower, upper = (beta - radius,) * r, (beta + radius,) * r
        for w in product((F(1, bound), F(bound), 1), repeat=r):
            assert cost(upper, w) < min(cost(x, w) for x in corners)
            full += 1
        for w in product((0, 1, b, b + 1, 2 * b), repeat=r):
            if min(w) == 0:
                assert min(cost(x, w) for x in corners) == 0
                lost += 1
            elif max(w) > b * min(w):
                v = tuple(min(t, b * min(w)) for t in w)
                assert min(cost(x, v) for x in corners) == u * min(w)
                assert cost(lower, v) > u * min(w)
                assert all(a <= d for a, d in zip(v, w, strict=True))
                truncated += 1
        for size in range(1, r):
            for subset in combinations(range(r), size):
                assert any(all(x[i] == 0 for i in subset) for x in corners)
    print("protected prices", full, "zero coordinates", lost, "truncations", truncated)


def common_codes():
    # Independent tables use different perfect block lengths. The minimum
    # count over each sender's receivers implements their shared message.
    checked = 0
    for users in range(2, 6):
        tables = [subset for size in range(1, users + 1)
                  for subset in combinations(range(users), size)]
        for lengths in product(range(1, 5), repeat=users):
            n = lcm(*lengths)
            for i in range(users):
                accounts = [(lengths[len(s) - 1], 2 ** (1 + len(s)) + i + sum(s))
                            for s in tables if i in s]
                count = min(k ** (n // m) for m, k in accounts)
                assert all(count ** m <= k ** n for m, k in accounts)
                assert any(count ** m == k ** n for m, k in accounts)
                checked += 1
    print("simultaneous code sizes", checked)


if __name__ == "__main__":
    caps()
    common_codes()
