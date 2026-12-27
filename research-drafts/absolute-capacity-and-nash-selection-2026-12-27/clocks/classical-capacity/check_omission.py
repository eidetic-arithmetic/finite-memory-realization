"""Finite comparisons for absolute-polytopes.tex. All information tests are exact."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_absolute import conditional


def substituted_words():
    rng = Random(3124006)
    tests = swaps = switches = 0
    for n in range(1, 7):
        for _ in range(60):
            # Two possible primaries. Each book is sampled by a single
            # independent index for the entire word, including erasures.
            books = [[tuple((rng.randrange(2), rng.randrange(2)) for _ in range(n))
                      for _ in range(2)] for _ in range(2)]
            users = list(product(*books))
            ys = [tuple(tuple(rng.randrange(2) for _ in range(5)) for _ in range(n))
                  for _ in range(4)]
            ref = []
            for t in range(n):
                labels = [y[t][1:3] for y in ys if y[t][0]]
                ref.append(Counter(labels).most_common(1)[0][0] if labels else (0, 0))
            for a in range(2):
                times = [t for t in range(n) if ref[t][0] == a]
                switches += len({ref[t][1] for t in times}) > 1
                side, real, assumed, actual, clone = [], [], [], [], []
                changed = 0
                for x, y, aux in product(users, ys, users):
                    side.append((y, aux))
                    left, right, pub, copied = [], [], [], []
                    for t in times:
                        on, group, primary, tag, use = y[t]
                        v = ref[t][1]
                        flag, bit = x[v][t]
                        match = on and group == a and primary == v
                        change = not (match and aux[primary][t][0])
                        changed += change
                        value = tag if group == a else 1
                        pub.append(on * value * x[primary][t][0])
                        copied.append(on * value * aux[primary][t][0])
                        valid = on * (group == a) * x[primary][t][0]
                        left.append((valid * (x[primary][t][1] ^ tag), valid * use))
                        right.append((flag * (bit ^ (0 if change else tag)),
                                      flag * (1 if change else use)))
                    actual.append(tuple(pub))
                    clone.append(tuple(copied))
                    real.append(tuple(left))
                    assumed.append(tuple(right))
                assert Counter(actual) == Counter(clone)
                split = [[tuple(row[k] for k, t in enumerate(times) if ref[t][1] == v)
                          for row in assumed] for v in range(2)]
                assert conditional(assumed, side) == prod(conditional(u, side) for u in split)
                assert conditional(assumed, side) <= 4**changed * conditional(real, side)
                swaps += changed
                tests += 1
    print("word comparisons, changes, mixed-primary subwords", tests, swaps, switches)


def flag_laws():
    tests = 0
    for a, d, u, j0 in product(range(9), repeat=4):
        p1, p2, w, j = (F(k, 8) for k in (a, d, u, j0))
        maximum = max(p1, p2)
        p = w * p1 + (1 - w) * p2
        assert p <= maximum and (1 - p1) * (1 - p2) <= 1 - maximum
        z = p * j
        eps = min(w, 1 - w)
        xi = 1 - j * (1 - eps) * (p1 if w >= F(1, 2) else p2)
        assert 1 - z <= xi <= 1 - z + eps
        for g in (F(0), F(1, 3), F(1)):
            assert j * (g * w + (1 - g) * (1 - w)) <= j * (1 - eps)
            if min(j, p) >= F(1, 2):
                assert 6 * eps <= 100 * j * eps
            gap = 13 * (1 - z) - (1 - j) * (13 - maximum / 17)
            if min(j, p) >= F(1, 2):
                assert gap >= (1 - z) / 34
            else:
                assert gap >= (p + j) / 51
            tests += 1
    print("changing-primary flag comparisons", tests)


def lost_axis():
    rng = Random(343112)
    tests = ties = 0
    for n in range(2, 7):
        for _ in range(8):
            maxima = [rng.randint(1, 21) for _ in range(n)]
            # A point v beyond the simplex with sparse support. There can
            # be other vertices with an entirely different zero set.
            extra = [[rng.randrange(a + 1) for a in maxima] for _ in range(n + 1)]
            pair = rng.sample(range(n), 2)
            extra.append([a if i in pair else 0 for i, a in enumerate(maxima)])
            for w in product(range(1, 5), repeat=n):
                axes = [p * x for p, x in zip(w, maxima)]
                rest = max(sum(p * x for p, x in zip(w, v)) for v in extra)
                total = max(max(axes), rest)
                assert total - min(axes) >= 1
                # Add 1/(5n) to every other coordinate of the omitted point.
                upper = [max(total * 5*n, axes[i] * 5*n + sum(w) - w[i])
                         for i in range(n)]
                assert min(upper) == total * 5*n
                ties += sum(x == total for x in axes + [rest]) > 1
                tests += 1
    print("omitted axes, tied maxima", tests, ties)


if __name__ == "__main__":
    substituted_words()
    flag_laws()
    lost_axis()
