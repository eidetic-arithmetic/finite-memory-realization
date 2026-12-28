"""Exact scalar checks for the one-sided extension, with F1=0 and F2=xy."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, product


T0 = Q(1, 2)
ETA = Q(1, 8)
EPSILON = Q(1, 2)
SIGNAL = Q(3, 4)
COVARIANCE = SIGNAL**2


def section(mean):
    return (mean, Q(0), Q(0))


def graph(t):
    return (Q(0), t, ETA * t**2)


def mix(weight, first, second):
    return tuple(weight * a + (1 - weight) * b for a, b in zip(first, second))


def payoff(row, column):
    x, s, a = row
    y, t, b = column
    return x * y + COVARIANCE * (s * t + a * b)


def sampled_payoff(row, column):
    x, s, a = row
    y, t, b = column
    result = Q(0)
    for first, second in product((-SIGNAL, SIGNAL), repeat=2):
        left = x + s * first + a * second
        right = y + t * first + b * second
        assert -1 <= left <= 1 and -1 <= right <= 1
        result += left * right / 4
    return result


def mixtures(atoms):
    return {
        mix(weight, first, second)
        for first, second in combinations_with_replacement(atoms, 2)
        for weight in (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
    }


def check(endpoint):
    sections = [section(Q(-1)), section(Q(0)), section(Q(1))]
    box = list(product((Q(-1, 4), Q(1, 4)), (Q(1, 32), Q(1, 16)),
                       (Q(1, 256), Q(1, 128))))
    row_extra = (Q(0), Q(1), Q(0))
    endpoint_action = graph(endpoint)
    graph_points = [graph(t) for t in (T0, (T0 + endpoint) / 2, endpoint)]
    column_atoms = sections + box + graph_points
    rows = mixtures(sections + box + [row_extra])
    columns = mixtures(column_atoms)

    assert COVARIANCE * T0 > abs(row_extra[0])
    assert payoff(row_extra, endpoint_action) == max(
        payoff(row_extra, column) for column in columns
    )

    active = inactive = 0
    for row in rows:
        x, s, a = row
        best = max(abs(x), payoff(row, endpoint_action))
        assert best == max(payoff(row, column) for column in column_atoms)
        if s > 0:
            for column_box_point in box:
                y, _, _ = column_box_point
                alternative = mix(EPSILON, endpoint_action, section(y / (1 - EPSILON)))
                assert alternative[0] == y
                assert payoff(row, alternative) > payoff(row, column_box_point)
            for point in graph_points[:-1]:
                t = point[1]
                assert payoff(row, endpoint_action) - payoff(row, point) == (
                    COVARIANCE * (endpoint - t) * (s + a * ETA * (endpoint + t))
                ) > 0

        for column in columns:
            y, t, b = column
            value = payoff(row, column)
            assert value == sampled_payoff(row, column) <= best
            if value == best:
                if s * t > 0:
                    assert b / t == ETA * endpoint
                    active += 1
                else:
                    assert x * y == abs(x)
                    inactive += 1

    assert active and inactive
    return len(rows) * len(columns), active, inactive


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization to enable assertions")
    for color, endpoints in (("tensor", (Q(5, 8), Q(3, 4))),
                             ("commuting", (Q(7, 8), Q(15, 16)))):
        results = [check(endpoint) for endpoint in endpoints]
        pairs, active, inactive = map(sum, zip(*results))
        print(f"{color}: {pairs} profiles, {active} active and {inactive} inactive equilibria")
