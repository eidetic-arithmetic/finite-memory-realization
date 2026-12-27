#!/usr/bin/env python3
"""Check finite witnesses for the public AND profile classification exactly."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import prod

from meet_equilibria_check import inner, matrix_rank


def check_public_simulation():
    """Expand a finite Hilbert table into joint Bernoulli patterns."""
    weights = (Fraction(1, 6), Fraction(1, 3), Fraction(1, 2))
    bottom = (0, 0, 0)
    top = (1, 1, 1)
    shared = (0, 1, 0)
    rows = (bottom, top, shared, (Fraction(1, 3), Fraction(1, 2), Fraction(3, 4)))
    columns = (bottom, top, shared, (Fraction(2, 3), 0, Fraction(1, 2)))
    probabilities_by_seed = list(zip(*rows, *columns, strict=True))
    law = []
    for labels in product((0, 1), repeat=len(rows) + len(columns)):
        mass = sum(
            weight
            * prod(
                probability if label else 1 - probability
                for label, probability in zip(labels, probabilities, strict=True)
            )
            for weight, probabilities in zip(weights, probabilities_by_seed, strict=True)
        )
        if mass:
            law.append((mass, labels[:len(rows)], labels[len(rows):]))

    assert sum(mass for mass, _, _ in law) == 1
    assert all(left[:2] == right[:2] == (0, 1) for _, left, right in law)
    assert all(left[2] == right[2] for _, left, right in law)
    for i, j in product(range(len(rows)), range(len(columns))):
        assert sum(mass * left[i] * right[j] for mass, left, right in law) == inner(
            weights, rows[i], columns[j]
        )


def check_cut_geometry():
    """Check an anchored cut law and both sharp probe bounds."""
    weights = (Fraction(1, 12), Fraction(1, 6), Fraction(1, 4), Fraction(1, 2))
    profiles = list(product((0, 1), repeat=len(weights)))
    probes = list(product((0, Fraction(1, 2), 1), repeat=len(weights)))
    p = [inner(weights, profile, profiles[-1]) for profile in profiles]
    gram = [[inner(weights, left, right) for right in profiles] for left in profiles]
    distances = []
    for i, left in enumerate(profiles):
        row = []
        for j, right in enumerate(profiles):
            difference = tuple(a - b for a, b in zip(left, right, strict=True))
            cut_distance = sum(
                weight * abs(value) for weight, value in zip(weights, difference, strict=True)
            )
            assert cut_distance == p[i] + p[j] - 2 * gram[i][j]
            row.append(cut_distance)

            probe_values = [inner(weights, difference, probe) for probe in probes]
            assert max(probe_values) == inner(weights, difference, left) == p[i] - gram[i][j]
            assert min(probe_values) == inner(weights, difference, right) == gram[i][j] - p[j]
            assert max(map(abs, probe_values)) == (cut_distance + abs(p[i] - p[j])) / 2
        distances.append(row)

    assert distances[0] == p
    assert all(d + report == 1 for d, report in zip(distances[-1], p, strict=True))
    assert len(profiles) == 2 ** matrix_rank(gram)
    first = profiles.index((1, 1, 0, 0))
    second = profiles.index((0, 0, 1, 0))
    assert p[first] == p[second] == Fraction(1, 4)
    assert distances[first][second] == Fraction(1, 2)


def check_noncut_certificate():
    """Check the five-point metric, its Gram matrix and the cut separator."""
    half = Fraction(1, 2)
    interior_distance = Fraction(3, 4)
    distances = [
        [0, 1, half, half, half],
        [1, 0, half, half, half],
        [half, half, 0, interior_distance, interior_distance],
        [half, half, interior_distance, 0, interior_distance],
        [half, half, interior_distance, interior_distance, 0],
    ]
    for i, j, k in product(range(5), repeat=3):
        assert distances[i][j] == distances[j][i]
        assert (distances[i][j] == 0) == (i == j)
        assert distances[i][k] <= distances[i][j] + distances[j][k]
        assert distances[0][i] + distances[i][1] == 1

    p = distances[0]
    gram = [
        [Fraction(p[i] + p[j] - distances[i][j], 2) for j in range(5)]
        for i in range(5)
    ]
    laplacian_vectors = ((1, -1, 0), (1, 0, -1), (0, 1, -1))
    for i, j in product(range(3), repeat=2):
        schur_entry = gram[i + 2][j + 2] - p[i + 2] * p[j + 2]
        assert schur_entry == Fraction(sum(v[i] * v[j] for v in laplacian_vectors), 8)
    assert matrix_rank(gram) == 3

    witness_edges = list(combinations(range(2, 5), 2))
    assert sum(distances[i][j] for i, j in witness_edges) == Fraction(9, 4)
    for bits in product((0, 1), repeat=5):
        assert sum(abs(bits[i] - bits[j]) for i, j in witness_edges) <= 2


def check_top_deviations():
    """Test the regret identity throughout a rational strategy grid."""
    weights = (Fraction(1, 6), Fraction(1, 3), Fraction(1, 2))
    grid = list(product((0, Fraction(1, 3), Fraction(1, 2), 1), repeat=len(weights)))
    top = (1,) * len(weights)
    for left, right in product(grid, repeat=2):
        current = inner(weights, left, right)
        gains = inner(weights, left, top) + inner(weights, top, right) - 2 * current
        defects = sum(
            mass * ((f - h) ** 2 + f * (1 - f) + h * (1 - h))
            for mass, f, h in zip(weights, left, right, strict=True)
        )
        assert gains == defects >= 0
        assert (gains == 0) == (left == right and all(f in (0, 1) for f in left))


def arc_segments(start, length):
    """Split an arc at the origin in exact rational coordinates."""
    end = start + length
    if end <= 1:
        return ((start, end),)
    return ((start, 1), (0, end - 1))


def check_circle_geometry():
    """Compare the arc modulus and inverse separation with exact intersections."""
    starts = [Fraction(k, 8) for k in range(8)]
    lengths = [Fraction(k, 8) for k in range(9)]
    for p, q, a, b in product(lengths, lengths, starts, starts):
        overlap = sum(
            max(0, min(end, other_end) - max(begin, other_begin))
            for (begin, end), (other_begin, other_end) in product(
                arc_segments(a, p), arc_segments(b, q)
            )
        )
        distance = p + q - 2 * overlap
        delta = min(abs(a - b), 1 - abs(a - b))
        assert 0 <= distance <= abs(p - q) + 2 * delta
        if p == q:
            assert distance == 2 * min(delta, p, 1 - p)


def damped_arc(length, start, damping):
    """Sample a rational arc exactly on an eighth-grid partition."""
    bits = [int((Fraction(2 * k + 1, 16) - start) % 1 < length) for k in range(8)]
    return tuple((1 - damping) * bit + damping * length for bit in bits)


def check_generator_exposure():
    """Check fractional damping and binary exposure in a sample convex hull."""
    lengths = [Fraction(k, 8) for k in range(9)]
    starts = [Fraction(k, 8) for k in range(5)]
    dampings = [Fraction(0), Fraction(1, 8), Fraction(1, 2), Fraction(1)]
    for p, a, g in product(lengths, starts, dampings):
        arc = damped_arc(p, a, g)
        assert sum(arc) == 8 * p
        assert all(0 <= value <= 1 for value in arc)
        assert all(value in (0, 1) for value in arc) == (g == 0 or p in (0, 1))

    specifications = (
        (0, 0, 1), (8, 0, 1), (4, 0, 0), (4, 4, 0),
        (3, 1, 1), (4, 2, 4), (7, 3, 8),
    )
    generators = [
        damped_arc(Fraction(p, 8), Fraction(a, 8), Fraction(g, 8))
        for p, a, g in specifications
    ]
    binary_generators = {g for g in generators if all(value in (0, 1) for value in g)}
    assert len(binary_generators) == 4
    for indices in combinations_with_replacement(range(len(generators)), 4):
        mixture = tuple(
            Fraction(1, 4) * sum(generators[index][k] for index in indices) for k in range(8)
        )
        assert all(value in (0, 1) for value in mixture) == (mixture in binary_generators)
        for target in binary_generators:
            defect = sum(f + h - 2 * f * h for f, h in zip(target, mixture, strict=True))
            assert defect >= 0
            assert (defect == 0) == (target == mixture)


if __name__ == "__main__":
    check_public_simulation()
    check_cut_geometry()
    check_noncut_certificate()
    check_top_deviations()
    check_circle_geometry()
    check_generator_exposure()
    print("Checked public simulation, sharp payoff distances, Gram rank, and the cut obstruction.")
    print("Checked rational top deviations, arc geometry, damping, and convex-hull exposure.")
