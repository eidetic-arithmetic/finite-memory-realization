"""Exact checks of mode visibility, controller words and subset profiles."""
from itertools import combinations, product
from random import Random
from fractions import Fraction as F


def controllers():
    # Four rows would require four balanced, pairwise independent columns.
    balanced = [bits for bits in product(range(2), repeat=4) if sum(bits) == 2]
    tally = {}
    for d in (2, 3, 4):
        tally[d] = sum(all(len(set(zip(a, b, strict=True))) == 4
                           for a, b in combinations(cols, 2))
                       for cols in product(balanced, repeat=d))
    assert tally == {2: 24, 3: 48, 4: 0}
    print("ordered compatible balanced binary columns", tally)


def wiring():
    # All digraphs on 3 and 4 senders. Successes must have one name.
    counts = [0, 0, 0]
    for n in (3, 4):
        users = set(range(n))
        options = [[set(s) for k in range(1, n)
                    for s in combinations(sorted(users - {i}), k)]
                   for i in range(n)]
        for views in product(*options):
            pairwise = all(c & d for c, d in combinations(views, 2))
            conflict = False
            for word in product(range(2), repeat=n):
                seen = [{word[i] for i in view} for view in views]
                names = {next(iter(s)) for s in seen if len(s) == 1}
                conflict |= len(names) > 1
                counts[0] += 1
            assert pairwise != conflict
            counts[1 + int(pairwise)] += 1
    print("view assignments, conflicting and valid digraphs", counts)


def projections():
    rng = Random(3127)
    cases = 0
    for n in range(2, 8):
        subsets = [s for k in range(2, n + 1) for s in combinations(range(n), k)]
        z = {s: F(rng.randint(0, 16), 16) for s in subsets}
        height = 2 + n * (4 * n + 1)
        for s in subsets:
            costs = [height] * n
            costs[s[0]] = 4 * len(s) - z[s]
            for i in s[1:]:
                costs[i] = 4 * len(s)
            assert sum(costs[i] for i in s) == 4 * len(s) ** 2 - z[s]
            for t in subsets:
                assert sum(costs[i] for i in t) >= 4 * len(t) ** 2 - z[t]
                cases += 1
    print("independently specified subset constraints", cases)


if __name__ == "__main__":
    controllers()
    wiring()
    projections()
