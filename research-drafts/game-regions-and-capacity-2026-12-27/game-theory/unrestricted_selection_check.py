"""Exact checks on finite restrictions of the recommendation formulas."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from typing import NamedTuple


PATHS = ("00", "01", "10", "11")  # Continue each word by zeros.
B = ("B", "")
C = ("C", "")
POINTS = tuple(product(("D", "T+", "T-"), PATHS)) + (B, C)
DIAGONAL = Q(1, 4)
RECOMMENDATION_COST = dict(zip(PATHS, (Q(0), Q(1, 2), Q(0), Q(1, 4)), strict=True))
BASE_COST = {point: Q(1, 4) for point in POINTS}
BASE_COST[("D", "00")] = Q(0)
BASE_COST[C] = Q(1, 2)


class Action(NamedTuple):
    base: dict
    sign: Q
    recommendation: dict


def combine(*weighted_measures):
    result = defaultdict(Q)
    for coefficient, measure in weighted_measures:
        for point, weight in measure.items():
            result[point] += coefficient * weight
    return dict(result)


def x_kernel(left, right):
    if left == right:
        return DIAGONAL
    common_prefix = next(i for i, (a, b) in enumerate(zip(left, right, strict=True)) if a != b)
    return DIAGONAL * (1 - Q(1, 2 ** (common_prefix + 1)))


def y_kernel(left, right):
    if left[0] != right[0]:
        return Q(0)
    if left in (B, C):
        return DIAGONAL
    return x_kernel(left[1], right[1])


def kernel_integral(kernel, left, right):
    terms = (a * b * kernel(p, q) for (p, a), (q, b) in product(left.items(), right.items()))
    return sum(terms, Q(0))


def integrate(cost, measure):
    return sum((weight * cost[point] for point, weight in measure.items()), Q(0))


def tagged(recommendation, sign):
    tag = "T+" if sign == 1 else "T-"
    return {(tag, path): weight for path, weight in recommendation.items()}


def row_image(action, sign, recommendation_cost=RECOMMENDATION_COST):
    base, x, eta = action
    mass = sum(eta.values())
    transfer = integrate(recommendation_cost, eta)
    recommendation = tagged(eta, sign)
    recommendation[B] = mass - transfer
    recommendation[C] = transfer
    return combine((Q(1), base), (Q(1, 2), recommendation)), x + sign * mass


def column_image(action, sign):
    base, y, lam = action
    return combine((Q(1), base), (Q(1), tagged(lam, sign))), y + sign * sum(lam.values())


def base_report(left, right):
    base_left, sign_left = left
    base_right, sign_right = right
    sign_product = sign_left * sign_right
    return (
        sign_product - integrate(BASE_COST, base_left),
        sign_product + kernel_integral(y_kernel, base_left, base_right),
    )


def extension_report(row, column, recommendation_cost=RECOMMENDATION_COST):
    reports = [
        base_report(row_image(row, sign, recommendation_cost), column_image(column, sign))
        for sign in (-1, 1)
    ]
    return tuple(Q(a + b, 2) for a, b in zip(*reports, strict=True))


def closed_report(row, column):
    a, x, eta = row
    _, y, lam = column
    t = sum(eta.values(), Q(0))
    s = sum(lam.values(), Q(0))
    row_mean = combine(*[(Q(1, 2), row_image(row, sign)[0]) for sign in (-1, 1)])
    column_mean = combine(*[(Q(1, 2), column_image(column, sign)[0]) for sign in (-1, 1)])
    sign_product = x * y + t * s
    return (
        sign_product - integrate(BASE_COST, a) - t / 4 - integrate(RECOMMENDATION_COST, eta) / 8,
        sign_product
        + kernel_integral(y_kernel, row_mean, column_mean)
        + kernel_integral(x_kernel, eta, lam) / 4,
    )


def check_kernel():
    for left, right in product(POINTS, repeat=2):
        value = y_kernel(left, right)
        assert 0 <= value <= DIAGONAL
        assert (value == DIAGONAL) == (left == right)

    word_length = len(PATHS[0])
    for coordinates in product((-1, 0, 1), repeat=len(PATHS)):
        weights = dict(zip(PATHS, coordinates, strict=True))
        tail = Q(1, 2**word_length) * sum(weight**2 for weight in coordinates)
        partition_energy = tail
        for length in range(word_length):
            prefix_masses = defaultdict(int)
            for path, weight in weights.items():
                prefix_masses[path[:length]] += weight
            partition_energy += Q(1, 2 ** (length + 1)) * sum(
                weight**2 for weight in prefix_masses.values()
            )
        assert kernel_integral(x_kernel, weights, weights) == partition_energy / 4
        assert (partition_energy == 0) == (not any(coordinates))


def check_games():
    base_actions = [Action({point: Q(1)}, Q(sign), {}) for point, sign in product(POINTS, (-1, 1))]
    recommendations = [Action({}, Q(0), {path: Q(1)}) for path in PATHS]
    mixtures = [
        Action({B: Q(1, 4), C: Q(1, 3)}, Q(-1, 4), {"01": Q(1, 6), "11": Q(1, 4)}),
        Action({("D", "10"): Q(1, 2)}, Q(1, 3), {"00": Q(1, 3), "11": Q(1, 6)}),
    ]
    actions = base_actions + recommendations + mixtures
    for action in actions:
        for sign in (-1, 1):
            for measure, scalar in (row_image(action, sign), column_image(action, sign)):
                assert sum(measure.values()) == 1
                assert all(weight >= 0 for weight in measure.values())
                assert -1 <= scalar <= 1

    truncated_cost = {**RECOMMENDATION_COST, "11": Q(0)}
    for row, column in product(actions, repeat=2):
        report = extension_report(row, column)
        assert report == closed_report(row, column)
        if row in base_actions and column in base_actions:
            assert report == base_report((row.base, row.sign), (column.base, column.sign))

        truncated_report = extension_report(row, column, truncated_cost)
        transfer = row.recommendation.get("11", Q(0)) / 4
        assert truncated_report[0] - report[0] == transfer / 8
        assert abs(truncated_report[1] - report[1]) <= transfer / 8

    for recommended in (recommendations[0], recommendations[2]):
        report = extension_report(recommended, recommended)
        assert report == (Q(3, 4), Q(9, 8))
        assert all(extension_report(action, recommended)[0] <= report[0] for action in actions)
        assert all(extension_report(recommended, action)[1] <= report[1] for action in actions)

    at_base = Action({("D", "00"): Q(1)}, Q(1), {})
    report = extension_report(at_base, at_base)
    assert report == (Q(1), Q(5, 4))
    assert all(extension_report(action, at_base)[0] <= report[0] for action in actions)
    assert all(extension_report(at_base, action)[1] <= report[1] for action in actions)

    mixed_row = mixtures[0]
    base_optimal = mixed_row._replace(base={("D", "00"): Q(7, 12)})
    rec_optimal = mixed_row._replace(recommendation={"00": Q(5, 12)})
    for opponent in actions:
        starting_value = extension_report(mixed_row, opponent)[0]
        assert extension_report(base_optimal, opponent)[0] - starting_value == Q(11, 48)
        assert extension_report(rec_optimal, opponent)[0] - starting_value == Q(7, 384)

    # Finite payoff signatures separate the chosen mixed and pure actions.
    row_signatures = {tuple(extension_report(row, column) for column in actions) for row in actions}
    column_signatures = {tuple(extension_report(row, column) for row in actions) for column in actions}
    assert len(row_signatures) == len(column_signatures) == len(actions)


if __name__ == "__main__":
    check_kernel()
    check_games()
    print("Exact checks passed for fixed public prices and unrestricted Nash selection.")
