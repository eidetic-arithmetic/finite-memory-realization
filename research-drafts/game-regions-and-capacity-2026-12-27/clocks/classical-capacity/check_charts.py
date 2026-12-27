"""Small exact tests for the common-label repair and square placement.

The polynomial estimates and asymptotic realizations are in the paper.
The tests treat every entropy as a log of a rational number.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import prod
from random import Random

from check_absolute import conditional, volume


def repair():
    checked = paths = 0
    n = 4
    for p in permutations(range(n)):
        for labels, schedule in product(product(range(2), repeat=n), repeat=2):
            bad = {i for i in range(n)
                   if labels[i] != schedule[i] or labels[i] != labels[p[i]]}
            cut = {i for i in range(n) if schedule[i] != schedule[p[i]]}
            assert len(cut) <= 2 * len(bad)
            assert all(i in bad or p[i] in bad for i in cut)
            new = list(p)
            for name in range(2):
                sources = sorted(i for i in cut if schedule[i] == name)
                targets = sorted(p[i] for i in cut if schedule[p[i]] == name)
                for i, j in zip(sources, targets, strict=True):
                    new[i] = j
            assert sorted(new) == list(range(n))
            assert all(schedule[new[i]] == schedule[i] for i in range(n))
            checked += 1
            for length in range(5):
                for direction in (-1, 1):
                    v = tuple(range(n))
                    w = v
                    for _ in range(length):
                        if direction > 0:
                            v, w = tuple(p[i] for i in v), tuple(new[i] for i in w)
                        else:
                            v, w = tuple(p.index(i) for i in v), tuple(new.index(i) for i in w)
                    changed = sum(i != j or labels[i] != schedule[j]
                                  for i, j in zip(v, w, strict=True))
                    assert changed <= (2 * length + 1) * len(bad)
                    paths += 1
    print("label repairs", checked, "path pullbacks", paths)


def rounding():
    # Include the ceiling, the nominal seam and worst rounding errors.
    checks = 0
    for step in (F(1, 64), F(1, 101), F(1, 256)):
        width = F(1, 6)
        for i in range(600):
            x, y = F(i, 509), F(3 * i + 7, 134)
            c = 0 if x <= width / 2 else step * round(x / step)
            d = step * round(y / step)
            for a, b in product((-step, 0, step), repeat=2):
                left = max(0, c - width / 2 + a) if c else F(0)
                top = d + width / 2 + b
                assert (left == 0 or left < x) and x < left + width
                assert top - width < y < top
                u, v = (x - left) / width, (top - y) / width
                assert 0 <= u < 1 and 0 < v < 1
                assert left + width * u == x and top - width * v == y
                checks += 1
    print("relative-open square placements", checks)


def sampling():
    # Check selected array entropy with dependent data, unequal array
    # alphabets, arbitrary dependence of selectors and extra inputs.
    rng = Random(273862)
    counts = defaultdict(int)
    for n in range(1, 5):
        for _ in range(120):
            radices = [rng.choice((1, 2, 3, 5)) for _ in range(n)]
            index_count = max(2, max(radices) ** 2 * 2)
            # Work with low-dimensional supports and repetitions.
            size = rng.randint(2, 12)
            left = [tuple(tuple(rng.randrange(r) for _ in range(index_count))
                          for r in radices) for _ in range(size)]
            inds = [tuple(rng.randrange(index_count) for _ in range(n))
                    for _ in range(rng.randint(2, 7))]
            total = len(inds) * size
            entries, side = [], []
            for fields, indices in product(left, inds):
                entries.append(tuple(a[i] for a, i in zip(fields, indices, strict=True)))
                side.append(indices)
            loss = prod(radices) ** total / conditional(entries, side)
            data = (prod(radices) ** (size * index_count) / volume(left)) ** len(inds)
            selector = (index_count ** (len(inds) * n) / volume(inds)) ** size
            assert loss ** 2 <= data * selector
            counts[len(set(radices))] += 1
    print("selected lists by number of distinct alphabet sizes", dict(sorted(counts.items())))


if __name__ == "__main__":
    repair()
    rounding()
    sampling()
