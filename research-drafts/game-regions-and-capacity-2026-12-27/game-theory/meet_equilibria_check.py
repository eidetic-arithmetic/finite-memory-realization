#!/usr/bin/env python3
"""Check finite meet realizations and the approximation bounds over rationals."""

from fractions import Fraction
from itertools import accumulate, product


def matrix_rank(rows):
    """Return the rank by exact elimination."""
    basis = {}
    for row in rows:
        remainder = list(map(Fraction, row))
        for pivot, vector in sorted(basis.items()):
            coefficient = remainder[pivot]
            if coefficient:
                remainder = [
                    value - coefficient * basis_value
                    for value, basis_value in zip(remainder, vector, strict=True)
                ]
        for pivot, coefficient in enumerate(remainder):
            if coefficient:
                basis[pivot] = [value / coefficient for value in remainder]
                break
    return len(basis)


def quantile_law(probabilities):
    """Return the masses and joint label patterns of a common quantile."""
    cumulative = [tuple(accumulate(distribution)) for distribution in probabilities]
    cuts = sorted({0, *(cut for distribution in cumulative for cut in distribution)})
    return [
        (end - begin, [sum(cut <= begin for cut in distribution) for distribution in cumulative])
        for begin, end in zip(cuts[:-1], cuts[1:], strict=True)
    ]


def check_quantile_rank():
    """Use a square to check that scalar centering preserves the vector rank."""
    vertices = [(0, 0), (1, 0), (0, 1), (1, 1)]
    probabilities = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    probabilities += [
        (Fraction(1, 2), 0, 0, Fraction(1, 2)),
        (0, Fraction(1, 4), Fraction(3, 4), 0),
    ]
    law = quantile_law(probabilities)
    rows = range(len(probabilities))
    assert sum(mass for mass, _ in law) == 1
    assert all(labels[:4] == list(range(4)) for _, labels in law)
    vector_table = [
        [
            tuple(
                sum(mass * vertices[min(labels[i], labels[j])][coordinate] for mass, labels in law)
                for coordinate in range(2)
            )
            for j in rows
        ]
        for i in rows
    ]
    assert [vector_table[i][i] for i in rows] == [
        tuple(
            sum(probability * vertex[coordinate] for probability, vertex in zip(row, vertices, strict=True))
            for coordinate in range(2)
        )
        for row in probabilities
    ]
    scalar_table = [[value[0] + 2 * value[1] for value in row] for row in vector_table]
    threshold_table = [
        [int(labels[i] >= level) for _, labels in law for level in range(1, 4)]
        for i in rows
    ]
    flattened = [[coordinate for cell in row for coordinate in cell] for row in vector_table]
    assert matrix_rank(flattened) == matrix_rank(scalar_table) == matrix_rank(threshold_table) == 5
    top = len(vertices) - 1
    assert all(row[top] == row[i] == max(row) for i, row in enumerate(scalar_table))


def inner(weights, left, right):
    return sum(weight * a * b for weight, a, b in zip(weights, left, right, strict=True))


def coordinate_mix(left, right, weight):
    return tuple(weight * a + (1 - weight) * b for a, b in zip(left, right, strict=True))


def check_subset_grid():
    for dimension in range(1, 7):
        denominator = 2**dimension - 1
        weights = [Fraction(2**index, denominator) for index in range(dimension)]
        patterns = list(product((0, 1), repeat=dimension))
        diagonal = sorted(inner(weights, pattern, pattern) for pattern in patterns)
        assert diagonal == [Fraction(index, denominator) for index in range(denominator + 1)]
        assert matrix_rank(patterns) == dimension
        grid_error = Fraction(1, 2 * denominator)
        assert all(
            min(abs(midpoint - report) for report in diagonal) == grid_error
            for midpoint in (Fraction(2 * index + 1, 2 * denominator) for index in range(denominator))
        )


def fractional_generator(index, levels, last):
    return tuple(int(bit) for bit in f"{index:0{levels}b}") + (last,)


def check_approximate_packing():
    levels = 6
    mesh = Fraction(1, 2**levels)
    weights = [Fraction(1, 2**level) for level in range(1, levels + 1)] + [mesh]
    tops = (1,) * len(weights)
    profiles = [
        fractional_generator(index, levels, Fraction(1, 2))
        for index in range(0, 2**levels, 8)
    ]
    means = [inner(weights, profile, tops) for profile in profiles]
    reports = [inner(weights, profile, profile) for profile in profiles]
    regret = mesh / 4
    separation = 8 * mesh
    assert all(mean - report == regret for mean, report in zip(means, reports, strict=True))
    assert reports == [index * separation + mesh / 4 for index in range(len(profiles))]

    # Draw both players' bits independently given the same atom. The row
    # Gram matrix repeats a draw in its diagonal, whereas the cross table
    # uses an independent second draw there.
    cross = [
        [4 * inner(weights, x, y) - 2 * means[i] - 2 * means[j] + 1 for j, y in enumerate(profiles)]
        for i, x in enumerate(profiles)
    ]
    gram = [[1 if i == j else cell for j, cell in enumerate(row)] for i, row in enumerate(cross)]
    assert all(
        abs(gram[i][j] - cross[i][j]) <= 4 * regret
        for i, j in product(range(len(profiles)), repeat=2)
    )
    s = separation - regret
    beta = (s - 4 * regret) / (s + 4 * regret)
    for i, j in product(range(len(profiles)), repeat=2):
        if i == j:
            continue
        t = 1 - gram[i][j]
        assert t >= 2 * s
        assert gram[i][i] - gram[i][j] == t
        assert gram[j][i] - gram[j][j] == -t
        assert all(abs(row[i] - row[j]) <= t for row in gram)
        values = [row[i] - row[j] for row in cross]
        assert values[i] - values[j] >= beta * (max(values) - min(values))


def check_extra_reports():
    weights = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]
    tops = (1, 1, 1)
    generators = [(0, 0, 0), (1, 1, 1), (1, 0, Fraction(1, 2)), (0, 1, Fraction(3, 4))]
    reports = [inner(weights, generator, generator) for generator in generators]
    gamma = max(
        inner(weights, generator, tops) - report
        for generator, report in zip(generators, reports, strict=True)
    )
    mixtures = [
        coordinate_mix(left, right, Fraction(numerator, 4))
        for left, right, numerator in product(generators, generators, range(5))
    ]
    for x, y in product(mixtures, repeat=2):
        report = inner(weights, x, y)
        first_gain = inner(weights, tops, y) - report
        second_gain = inner(weights, x, tops) - report
        assert min(abs(report - target) for target in reports) <= gamma + second_gain + 2 * first_gain


if __name__ == "__main__":
    check_quantile_rank()
    check_subset_grid()
    check_approximate_packing()
    check_extra_reports()
    print("Quantile rank, subset sums, approximate packing, and extra reports checked.")
