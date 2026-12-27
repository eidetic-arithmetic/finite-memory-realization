"""Exact arithmetic checks for the fixed Nash target constructions."""

from fractions import Fraction
from itertools import product


VALUE = Fraction(1, 64)
SCALE = Fraction(1, 1024)
INCREMENT = SCALE**2 / 16


def check_graph_bounds():
    """Check the rational margins used for concavity, height and joins."""
    assert INCREMENT == Fraction(1, 16777216)
    assert SCALE == VALUE / 16
    assert Fraction(7, 2) + 3 < 10
    assert Fraction(27, 4) + 3 < 10
    assert 10 * INCREMENT < 2 * SCALE**2
    assert (
        3 * VALUE / 4
        < VALUE - 17 * INCREMENT / 16 - 5 * SCALE**2 / 4
        < VALUE + 17 * INCREMENT / 16
        < Fraction(1, 16)
    )
    assert 3 * SCALE / 2 + Fraction(1, 4) < Fraction(1, 2)
    assert (1 - VALUE / 4) ** 2 > Fraction(3, 4)
    assert 2 * INCREMENT < VALUE * SCALE / 4
    assert VALUE - INCREMENT - 2 * SCALE > VALUE / 2
    assert INCREMENT < VALUE**2 / 2


def graph_score(y, z, weight):
    centered = y - Fraction(1, 2)
    return (z * weight + z**3) / (1 + weight) - z**4 * centered**2 / 4


def graph_score_z(y, z, weight):
    centered = y - Fraction(1, 2)
    return (weight + 3 * z**2) / (1 + weight) - z**3 * centered**2


def check_slices():
    """Check the stationary slices and derivative margins on rational grids."""
    points = [Fraction(index, 8) for index in range(9)]
    signed_points = [2 * point - 1 for point in points]
    for y, z, weight in product(points, signed_points, points):
        score = graph_score(y, z, weight)
        derivative = graph_score_z(y, z, weight)
        assert abs(score) <= Fraction(17, 16)
        assert weight / 2 + 5 * z**2 / 4 <= derivative < 4
        assert (derivative == 0) == (z == 0 and weight == 0)
    for weight in points:
        assert graph_score(Fraction(1, 2), -1, weight) == -1
        assert graph_score(Fraction(1, 2), 1, weight) == 1
        for y in points:
            assert graph_score(y, 0, weight) == 0
    for visible in signed_points:
        assert abs(visible) + (1 - visible**2) / 2 <= 1
        assert 1 - 2 * (1 - visible**2) / 4 >= Fraction(1, 2)


def check_endpoint_joins():
    """Verify the two three-dimensional ties using the squared heights."""
    join_reports = []
    for sign in (-1, 1):
        squared_norm = VALUE + sign * INCREMENT
        squared_height = squared_norm - SCALE**2
        graph_weight = (1 - SCALE) / (1 - 2 * SCALE + squared_norm)
        endpoint_weight = 1 - graph_weight
        assert squared_height > 0
        assert VALUE / 4 <= endpoint_weight < 1

        first = sign * (endpoint_weight + graph_weight * SCALE)
        report_with_endpoint = sign * first
        report_with_graph = sign * first * SCALE + graph_weight * squared_height
        report_with_self = first**2 + graph_weight**2 * squared_height
        formula = squared_height / (1 - 2 * SCALE + squared_norm)
        assert report_with_endpoint == report_with_graph == report_with_self == formula

        for weight in (Fraction(0), Fraction(1)):
            graph_z_derivative = INCREMENT * graph_score_z(
                Fraction(1, 2), sign, weight
            )
            support_z_derivative = (
                endpoint_weight * sign * SCALE
                + graph_weight * graph_z_derivative / 2
            )
            assert sign * support_z_derivative > 0
        join_reports.append(formula)

    assert 0 < join_reports[0] < join_reports[1] < VALUE < VALUE + INCREMENT < 1


def check_public_array_simulation():
    """Compute a whole public array using one shared fair-sign draw."""
    rows = [
        (Fraction(1, 3), Fraction(-1, 3), 0, Fraction(1, 3)),
        (-1, 0, 0, 0),
        (0, Fraction(1, 7), Fraction(2, 7), Fraction(4, 7)),
    ]
    columns = [
        (0, 0, Fraction(-1, 2), Fraction(1, 2)),
        (Fraction(-1, 5), Fraction(1, 10), Fraction(2, 5), 0),
    ]
    for dimension in (3, 4):
        sign_draws = list(product((-1, 1), repeat=dimension))
        for row, column in product(rows, columns):
            products = []
            for signs in sign_draws:
                row_scalar = sum(sign * value for sign, value in zip(signs, row))
                column_scalar = sum(sign * value for sign, value in zip(signs, column))
                assert abs(row_scalar) <= 1
                assert abs(column_scalar) <= 1
                products.append(row_scalar * column_scalar)
            mean = sum(products) / len(sign_draws)
            assert mean == sum(
                row[index] * column[index] for index in range(dimension)
            )


def check_dyadic_separation():
    """Check both sides of the gaps used to decode enumeration answers."""
    for index in range(20):
        point = Fraction(1, 2 ** (index + 1))
        lower_neighbor = point / 2
        assert point - lower_neighbor == Fraction(1, 2 ** (index + 2))
        assert point - 0 > point - lower_neighbor
        if index:
            upper_neighbor = 2 * point
            assert upper_neighbor - point > point - lower_neighbor


if __name__ == "__main__":
    check_graph_bounds()
    check_slices()
    check_endpoint_joins()
    check_public_array_simulation()
    check_dyadic_separation()
    print("Target selection exact checks passed.")
