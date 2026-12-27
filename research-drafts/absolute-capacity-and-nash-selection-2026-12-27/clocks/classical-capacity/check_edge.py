"""Finite checks for the first-ceiling test and sharp alphabet bound."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod


def signed_counts(rows, choice):
    return Counter(rows[x][0] for x in choice) == Counter(rows[x][1] for x in choice)


def witness(rows, fibres):
    # Try all one-letter sections before altering a single two-letter entry.
    if any(not signed_counts(rows, s) for s in product(*fibres)):
        return 1
    if all(u == v for u, v in rows):
        return 0
    z = next(i for i, (u, v) in enumerate(rows) if u != v)
    for group in fibres:
        for x, alt in product(group, repeat=2):
            if rows[x] == rows[alt]:
                continue
            assert rows[x][0] == rows[x][1] != rows[alt][0] == rows[alt][1]
            first = [x if x in g else g[0] for g in fibres]
            second = [z if z in g else g[0] for g in fibres]
            word = [(alt, j) if (i, j) == (x, z) else (i, j)
                    for i, j in product(first, second)]
            laws = [Counter((rows[i][0], rows[j][b]) for i, j in word) for b in (0, 1)]
            assert laws[0] != laws[1]
            return 2
    return 0


def witnesses():
    counts = Counter()
    for sizes, letters in [((1, 1, 2), 2), ((1, 2, 2), 2), ((1, 1, 2), 3),
                            ((2, 1), 3), ((2, 2), 3), ((1, 1, 1), 4)]:
        offsets = [sum(sizes[:i]) for i in range(len(sizes) + 1)]
        fibres = [list(range(offsets[i], offsets[i + 1])) for i in range(len(sizes))]
        for rows in product(product(range(letters), repeat=2), repeat=sum(sizes)):
            clean = all(len({rows[i] for i in g}) == 1 for g in fibres)
            vanishes = (all(u == v for u, v in rows)
                        or (clean and signed_counts(rows, [g[0] for g in fibres])))
            length = witness(rows, fibres)
            assert (length == 0) == vanishes
            counts[length] += 1
    assert all(counts[i] for i in range(3))
    print("small tables by minimum distinguishing length (0 = none)", dict(sorted(counts.items())))


def exp_divergence(column, masses):
    # 2^(m KL(W || P)) for an empirical column W of length m.
    n = len(column)
    return prod((F(c, n) / masses[i]) ** c for i, c in Counter(column).items())


def radius():
    checks = tight = 0
    for m in range(1, 6):
        for k in range(m + 1, 9):
            width = k - m + 1
            # Sorted reference masses. Test every column containing
            # the last atom, including repeats.
            for x in combinations_with_replacement((1, 2, 5), k):
                p = [F(v, sum(x)) for v in reversed(x)]
                for prefix in combinations_with_replacement(range(k), m - 1):
                    assert exp_divergence(prefix + (k - 1,), p) >= width
                    checks += 1
            core = list(range(m - 1))
            opt = [F(1, m)] * len(core) + [F(1, width * m)] * width
            for i in range(k):
                extra = i if i >= m - 1 else m - 1
                col = [i] + [j for j in core + [extra] if j != i]
                assert len(col) == m and col[0] == i
                assert exp_divergence(col, opt) == width
                tight += 1
    print("information radius cases", checks, "sharp columns", tight)


if __name__ == "__main__":
    witnesses()
    radius()
