#!/usr/bin/env python3
"""Exact finite checks for examples in strategic-recovery.tex."""

from collections import defaultdict
from fractions import Fraction
from itertools import product


def dot(left, right):
    return sum(x * y for x, y in zip(left, right, strict=True))


def dot_table(rows, columns):
    return tuple(tuple(dot(row, column) for column in columns) for row in rows)


def outer_table(rows, columns):
    return tuple(tuple(row * column for column in columns) for row in rows)


def weighted_table_sum(distribution, shape):
    row_count, column_count = shape
    return tuple(
        tuple(sum(weight * table[i][j] for table, weight in distribution)
              for j in range(column_count))
        for i in range(row_count)
    )


def pullback(table, maps):
    rows, columns = maps
    return tuple(tuple(table[i][j] for j in columns) for i in rows)


def compose(outer, inner):
    return tuple(outer[index] for index in inner)


def check_sign_simulation():
    for dimension in range(1, 6):
        vertices = [
            tuple(sign if axis == coordinate else 0 for coordinate in range(dimension))
            for axis in range(dimension)
            for sign in (-1, 1)
        ]
        interior = tuple(Fraction(1, 2 * dimension) for _ in range(dimension))
        rows = vertices + [interior]
        columns = list(reversed(rows))
        weight = Fraction(1, 2**dimension)
        distribution = []
        for signs in product((-1, 1), repeat=dimension):
            row_scores = [dot(row, signs) for row in rows]
            column_scores = [dot(column, signs) for column in columns]
            assert all(abs(score) <= 1 for score in row_scores + column_scores)
            distribution.append((outer_table(row_scores, column_scores), weight))
        assert weighted_table_sum(distribution, (len(rows), len(columns))) == dot_table(
            rows, columns
        )


def check_vertex_restriction():
    vertices = ((-1, 0), (1, 0), (0, 1))
    table = dot_table(vertices, vertices)
    identity = (0, 1, 2)
    positive = (0, 1, 1)
    negative = (0, 1, 0)
    one_step = {
        identity: Fraction(1, 2),
        positive: Fraction(1, 4),
        negative: Fraction(1, 4),
    }
    distribution = {identity: Fraction(1)}
    for depth in range(1, 7):
        next_distribution = defaultdict(Fraction)
        for old_map, old_weight in distribution.items():
            for new_map, new_weight in one_step.items():
                composite = compose(new_map, old_map)
                next_distribution[composite] += new_weight * old_weight
        distribution = next_distribution
        table_distribution = [
            (pullback(table, (index_map, index_map)), weight)
            for index_map, weight in distribution.items()
        ]
        assert weighted_table_sum(table_distribution, (3, 3)) == table
        assert distribution[identity] == Fraction(1, 2**depth)
        assert all(set(index_map) == {0, 1} for index_map in distribution
                   if index_map != identity)

    restricted = dot_table(vertices[:2], vertices[:2])
    assert weighted_table_sum(
        [(pullback(restricted, (index_map, index_map)), Fraction(1, 2))
         for index_map in (positive, negative)],
        (3, 3),
    ) == table
    assert all(abs(value) == 1 for row in restricted for value in row)


def energy(table):
    return sum(value**2 for row in table for value in row)


def quadratic_score(table, target):
    return -sum(
        (value - reference)**2
        for row, target_row in zip(table, target, strict=True)
        for value, reference in zip(row, target_row, strict=True)
    )


def check_committed_repetitions():
    target = ((1, 0), (0, 1))
    sign_tables = [outer_table(signs, signs) for signs in ((1, 1), (1, -1))]
    assert weighted_table_sum([(table, Fraction(1, 2)) for table in sign_tables],
                              (2, 2)) == target
    assert energy(target) == 2
    assert all(energy(table) == 4 for table in sign_tables)
    grid = tuple(Fraction(i, 2) for i in range(-2, 3))
    segment_tables = (outer_table(rows, columns)
                      for rows in product(grid, repeat=2)
                      for columns in product(grid, repeat=2))
    assert max(quadratic_score(table, target) for table in segment_tables) == -1
    assert quadratic_score(target, target) == 0

    for positive_probability in (Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)):
        report = {1: positive_probability, -1: 1 - positive_probability}
        single_mean = sum(value * probability for value, probability in report.items())
        paired_mean = sum(
            first * second * report[first] * report[second]
            for first, second in product(report, repeat=2)
        )
        assert paired_mean == single_mean**2
        assert paired_mean < sum(value**2 * probability for value, probability in report.items())


def check_cardinal_cap_certificate():
    # Orthogonal images of four cardinal directions contain the two axis
    # projections, along with their negatives. One squared projection is
    # at least 1/2, so a cap cutoff of 1/2 leaves no feasible image.
    cardinal = ((1, 0), (0, 1), (-1, 0), (0, -1))
    for numerator, denominator in product(range(-10, 11), range(1, 11)):
        parameter = Fraction(numerator, denominator)
        cosine = (1 - parameter**2) / (1 + parameter**2)
        sine = 2 * parameter / (1 + parameter**2)
        projections = tuple(dot((cosine, sine), direction) for direction in cardinal)
        assert max(projections)**2 >= Fraction(1, 2)
        assert max(projections) > Fraction(1, 2)


def main():
    check_sign_simulation()
    check_vertex_restriction()
    check_committed_repetitions()
    check_cardinal_cap_certificate()
    print("Strategic recovery examples verified with exact rational arithmetic.")


if __name__ == "__main__":
    main()
