"""Exact checks for the scalar witnesses in computing-recovery.tex."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product


SIGNS = (-1, 1)
M = ((-1, -1, -1), (-1, -1, 1), (-1, 1, 1))
M_INV = (
    (Q(-1, 2), 0, Q(-1, 2)),
    (0, Q(-1, 2), Q(1, 2)),
    (Q(-1, 2), Q(1, 2), 0),
)
Z = (Q(1, 2), 0, Q(1, 2))
V = (1, 0, -1)
ANCHORS = tuple(tuple(int(i == j) for i in range(3)) for j in range(3))


def multiply(a, b):
    return tuple(
        tuple(sum(x * y for x, y in zip(row, col)) for col in zip(*b))
        for row in a
    )


def form(x, y):
    return sum(x[i] * M[i][j] * y[j] for i, j in product(range(3), repeat=2))


def d(label):
    return Q(2, 2 ** (8 * label))


def delta(label):
    return Q(1, 2 ** (4 * label))


def tagged_point(label, stage):
    t = d(label) * Q(1, 2 ** (stage + 7)) * (1 + Q(1, 2**label))
    return t, ((1 - t) / 2, t**2, (1 - t) / 2)


def anchor_game():
    labels = (1, 2, 4, 7)
    tagged = {j: tagged_point(j, j + 2) for j in labels}
    generators = tuple((0, a) for a in ANCHORS)
    generators += tuple((j, tagged[j][1]) for j in labels)

    def payoff(x, y):
        j, a = x
        h, b = y
        return form(a, b) + (d(j) if j == h and j else 0)

    assert form(Z, Z) == Q(-1, 2)
    assert form(V, V) == 2
    assert len({t for t, _ in tagged.values()}) == len(labels)
    for j, (t, a) in tagged.items():
        assert (1 - a[0] - a[2], a[1]) == (t, t**2)
        for h, (r, b) in tagged.items():
            assert 2 * t * (1 - b[0] - b[2]) - b[1] == t**2 - (t - r)**2
            if h != j:
                assert (t - r)**2 > 0
        for y in generators:
            assert abs(payoff((j, a), y)) < 1

    for count, j in enumerate(labels, 1):
        retained = generators[:3 + count]
        table = tuple(tuple(payoff(x, y) for y in retained) for x in retained)
        size = len(table)
        factors = tuple(
            tuple(-x for x in tagged[h][1])
            + tuple(int(g == h) for g in labels[:count])
            for h in labels[:count]
        )
        inverse = tuple(
            tuple(
                (M_INV[r][s] if r < 3 and s < 3 else 0)
                + sum(w[r] * w[s] / d(h) for h, w in zip(labels[:count], factors))
                for s in range(size)
            )
            for r in range(size)
        )
        assert multiply(table, inverse) == tuple(
            tuple(int(r == s) for s in range(size)) for r in range(size)
        )
        assert sum(abs(x) for row in inverse for x in row) < 6 / d(j)

    for absent in (3, 5, 6, 8):
        def collapse(point):
            return (0, Z) if point[0] > absent else point

        for x, y in product(generators, repeat=2):
            assert abs(payoff(x, y) - payoff(collapse(x), collapse(y))) <= 2 * d(absent + 1)

    unseen = (4, 7)
    choices = tuple(dict(zip(unseen, signs)) for signs in product(SIGNS, repeat=2))

    def replace(point, signs):
        j, a = point
        if j not in unseen:
            return point
        return 0, tuple(z + delta(j) * signs[j] * v for z, v in zip(Z, V))

    for x, y in product(generators, repeat=2):
        mean = sum(Q(payoff(replace(x, signs), replace(y, signs))) for signs in choices) / len(choices)
        assert abs(mean - payoff(x, y)) <= 4 * max(tagged[j][0] for j in unseen)


@cache
def brute_edge_count(capacity):
    best = 0
    for i, j in combinations(range(len(capacity)), 2):
        if capacity[i] and capacity[j]:
            reduced = tuple(c - int(k in (i, j)) for k, c in enumerate(capacity))
            best = max(best, 1 + brute_edge_count(reduced))
    return best


def check_edge_count():
    checked = 0
    for size in range(1, 6):
        for capacity in product(range(5), repeat=size):
            formula = min(sum(capacity) // 2, sum(capacity) - max(capacity))
            assert brute_edge_count(capacity) == formula
            checked += 1
    return checked


def two_player_game():
    stages = {1: 1, 2: 2, 3: 4, 4: 8}
    tags = {j: Q(1, 2 ** (s + 6)) for j, s in stages.items()}
    vertices = ("-", "+", *tags)

    def payoff(x, y):
        x_sign = isinstance(x, str)
        y_sign = isinstance(y, str)
        if x_sign and y_sign:
            return 1 if x == y else -1
        if x_sign:
            return tags[y] ** 2
        if y_sign:
            return tags[x]
        if x == y:
            return 1
        return tags[x] if x < y else tags[y] ** 2

    for x, y in product(vertices, repeat=2):
        assert (payoff(x, y) == 1) == (x == y)
        dot = int(x == y) if isinstance(x, int) or isinstance(y, int) else payoff(x, y)
        assert abs(payoff(x, y) - dot) <= Q(1, 64)
    unseen = (3, 4)
    trials = tuple(dict(zip(unseen, signs)) for signs in product(("-", "+"), repeat=2))
    for x, y in product(vertices, repeat=2):
        mean = sum(Q(payoff(trial.get(x, x), trial.get(y, y))) for trial in trials) / len(trials)
        assert abs(mean - payoff(x, y)) <= max(tags[j] for j in unseen)
    shifted = []
    for x in ("+", *tags):
        row = []
        for y in ("+", *tags):
            row_mid = sum(Q(payoff(x, z)) for z in ("-", "+")) / 2
            col_mid = sum(Q(payoff(z, y)) for z in ("-", "+")) / 2
            row.append(payoff(x, y) - row_mid - col_mid)
        shifted.append(row)
    for i, row in enumerate(shifted):
        assert abs(row[i]) > sum(abs(v) for j, v in enumerate(row) if i != j)


def multiplayer_game():
    minus, plus, midpoint = "-", "+", "midpoint"
    edges = {1: (0, 1), 2: (0, 1), 3: (0, 2), 4: (2, 3), 5: (1, 3)}
    tags = {e: Q(1, 2 ** (e + 6)) for e in edges}
    n = 4
    incident = tuple(tuple(e for e, pair in edges.items() if i in pair) for i in range(n))
    lists = tuple((minus, plus, *labels) for labels in incident)
    profiles = tuple(product(*lists))

    def read(x):
        if x == minus:
            return -1, 0, 0
        if x == plus:
            return 1, 0, 0
        if x == midpoint:
            return 0, 0, 0
        return 0, tags[x], tags[x] ** 2

    def payoff(profile):
        signals, t, u = zip(*(read(x) for x in profile))
        return (
            sum(4 * n * signals[i] + t[i] + u[i] * signals[(i + 1) % n] for i in range(n))
            + sum(signals[i] * signals[j] for i, j in combinations(range(n), 2))
            + sum(profile[i] == e == profile[j] for e, (i, j) in edges.items())
        )

    scores = {profile: payoff(profile) for profile in profiles}
    assert [p for p in profiles if scores[p] == max(scores.values())] == [(plus,) * n]
    assert [p for p in profiles if scores[p] == min(scores.values())] == [(minus,) * n]
    unseen = (2, 4, 5)
    trials = tuple(dict(zip(unseen, signs)) for signs in product((minus, plus), repeat=len(unseen)))
    for profile in profiles:
        mean = sum(Q(payoff(tuple(trial.get(x, x) for x in profile))) for trial in trials) / len(trials)
        assert abs(mean - scores[profile]) <= 2 * n * max(tags[j] for j in unseen)

    base = (midpoint,) * n

    def at(profile, i, value):
        return profile[:i] + (value,) + profile[i+1:]

    for i in range(n):
        j = next(j for j in range(n) if j not in (i, (i + 1) % n))
        opponents = [at(base, j, plus)]
        for e in incident[i]:
            other = next(h for h in edges[e] if h != i)
            opponents.append(at(base, other, e))
        for r, x in enumerate((plus, *incident[i])):
            for s, b in enumerate(opponents):
                mixed = payoff(at(b, i, x)) - payoff(at(base, i, x)) - payoff(b) + payoff(base)
                if r or not s:
                    assert mixed == int(r == s)
    return len(profiles)


if __name__ == "__main__":
    anchor_game()
    two_player_game()
    capacity_cases = check_edge_count()
    profiles = multiplayer_game()
    print(f"Passed scalar recovery checks for {capacity_cases} capacities and {profiles} multiplayer profiles.")
