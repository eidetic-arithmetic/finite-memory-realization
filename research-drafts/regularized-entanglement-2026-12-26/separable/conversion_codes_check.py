#!/usr/bin/env python3
"""Exact finite checks for conversion-codes.tex."""

from collections import Counter
from fractions import Fraction
from itertools import product


def dot(left, right, prime):
    return sum(x * y for x, y in zip(left, right, strict=True)) % prime


def matvec(matrix, vector, prime):
    return tuple(dot(row, vector, prime) for row in matrix)


def transpose(matrix):
    return tuple(zip(*matrix, strict=True))


def matmul(left, right, prime):
    columns = transpose(right)
    return tuple(tuple(dot(row, column, prime) for column in columns) for row in left)


def rank(matrix, prime):
    rows = [[entry % prime for entry in row] for row in matrix]
    pivots = 0
    for column in range(len(rows[0])):
        pivot = next((i for i in range(pivots, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[pivots], rows[pivot] = rows[pivot], rows[pivots]
        divisor = pow(rows[pivots][column], -1, prime)
        rows[pivots] = [divisor * entry % prime for entry in rows[pivots]]
        for i in range(pivots + 1, len(rows)):
            multiple = rows[i][column]
            rows[i] = [
                (entry - multiple * pivot_entry) % prime
                for entry, pivot_entry in zip(rows[i], rows[pivots], strict=True)
            ]
        pivots += 1
    return pivots


def check_gram(matrix, prime, sign):
    columns = transpose(matrix)
    for i, left in enumerate(columns):
        for j, right in enumerate(columns):
            assert dot(left, right, prime) == sign * (i == j) % prime


def check_split(code, complement, query, prime):
    check_gram(code, prime, -1)
    split = [left + right for left, right in zip(code, complement, strict=True)]
    assert rank(split, prime) == len(split)
    assert matmul(transpose(complement), code, prime) == query


def lagrange_rows(nodes, targets, prime):
    rows = []
    for target in targets:
        row = []
        for node in nodes:
            value = 1
            for other in nodes:
                if other != node:
                    value = value * (target - other) * pow(node - other, -1, prime)
            row.append(value % prime)
        rows.append(tuple(row))
    return tuple(rows)


def check_seven():
    prime = 7
    mixer = ((5, 4, 4), (4, 5, 4), (4, 4, 5))
    check_gram(mixer, prime, 1)
    assert mixer == transpose(mixer)
    assert all(entry for row in mixer for entry in row)

    code = lagrange_rows((0, 1, 2), (3, 4, 5, 6), prime)
    complement = (4, -1, 4, 0)
    check_gram(code, prime, -1)
    assert rank([(*row, d) for row, d in zip(code, complement, strict=True)], prime) == 4
    query_coefficients = matvec(transpose(code), complement, prime)
    gram_complement = dot(complement, complement, prime)

    for constant, linear, cubic_parameter in product(range(prime), repeat=3):
        evaluations = tuple(
            (constant + linear * x + cubic_parameter * x * x) % prime
            for x in range(prime)
        )
        retained = evaluations[:3]
        encoded = matvec(code, retained, prime)
        assert encoded == evaluations[3:]
        assert dot(complement, encoded, prime) == cubic_parameter
        assert dot(query_coefficients, retained, prime) == cubic_parameter
        assert sum(value**3 for value in evaluations) % prime == -cubic_parameter**3 % prime

        for tau in range(prime):
            shifted = tuple(
                (value + d * tau) % prime
                for value, d in zip(encoded, complement, strict=True)
            )
            residual = sum(value**3 for value in (*shifted, *retained))
            offset_correction = sum(
                3 * value**2 * d * tau + 3 * value * (d * tau)**2 + (d * tau)**3
                for value, d in zip(encoded, complement, strict=True)
            )
            assert (residual + cubic_parameter**3 - offset_correction) % prime == 0
            query = (cubic_parameter + gram_complement * tau) % prime
            assert dot(shifted, complement, prime) == query

    # A shift for each mixer label, with no shift at u in the first
    # case and none at v in the second. In each case t shifts by one.
    shifts = ((0, -1, 1), (-1, 0, 1), (0, -3, 1))
    for row, shift in zip(mixer, shifts, strict=True):
        assert dot(row, shift, prime) == 0


def lift_cubic(value):
    return (value % 3)**3 % 9


def phase_residual(code, complement, retained, offset):
    encoded = matvec(code, retained, 3)
    shift = matvec(complement, offset, 3)
    return (
        sum(lift_cubic(value + delta) for value, delta in zip(encoded, shift, strict=True))
        + sum(lift_cubic(value) for value in retained)
    ) % 9


def check_three():
    prime = 3
    mixer = ((1, 1, 1), (1, -1, 0), (1, 1, -1))
    inverse = ((1, -1, 1), (1, 1, 1), (-1, 0, 1))
    for i, row in enumerate(inverse):
        assert matvec(transpose(mixer), row, prime) == tuple(int(i == j) for j in range(3))

    code = (
        (1, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0),
        (0, 1, 0, 0), (0, 0, 1, 1), (0, 0, 1, 2),
    )
    complement = ((1, 0), (2, 0), (0, 1), (0, 2), (1, 0), (0, 1))
    query = ((0, 0, 1, 1), (0, 0, 1, 2))
    check_split(code, complement, query, prime)
    for value, offset in product(range(prime), repeat=2):
        residual = (
            lift_cubic(value + offset) + lift_cubic(value - offset) + lift_cubic(value)
        ) % 9
        assert residual == 3 * (1 - offset**2) * value % 9
    for a in product(range(prime), repeat=4):
        for offset in product(range(prime), repeat=2):
            discrepancy = phase_residual(code, complement, a, offset)
            linear = sum(
                3 * (1 - delta**2) * value for delta, value in zip(offset, a[:2], strict=True)
            )
            program_phase = phase_residual(code, complement, (0, 0, *a[2:]), offset)
            assert discrepancy == (linear + program_phase) % 9

    shifts = ((1, 1, 0), (-1, 1, 0), (0, 1, 0))
    for row, shift in zip(inverse, shifts, strict=True):
        assert dot(row, shift, prime) == 0

    left = tuple((*row, 0, 0) for row in inverse)
    right = tuple((0, 0, row[2], row[0], row[1]) for row in inverse)
    labels = (*left, *right, (0, 0, 0, 1, 0), (1, 0, 0, 0, 0))
    for label in labels:
        assert 0 in (dot(label, (0, 1, 1, 0, 1), prime), dot(label, (1, 1, 1, 1, 1), prime))

    for base, h, x, y in product(range(prime), repeat=4):
        difference = sum(
            (-1)**(3 - i - j - k) * lift_cubic(base + i * h + j * x + k * y)
            for i, j, k in product(range(2), repeat=3)
        )
        assert difference % 9 == 6 * h * x * y % 9


def check_translated_three():
    mixer = tuple(tuple(map(int, row)) for row in (
        "120211", "110122", "021112", "011221", "020020", "000202",
    ))
    assert matvec(mixer, (1,) * 6, 3) == (1,) * 6
    basis = tuple(tuple(int(i == j) for j in range(5)) for i in range(5))
    code = (
        *(row + (0,) * 5 for row in mixer),
        *((0,) * 6 + row for row in basis for _ in range(2)),
    )
    query = tuple(row + (2,) + (0,) * 5 for row in basis)
    orthogonal = ((0,) * 5,) * 6 + tuple(
        tuple(sign * value % 3 for value in row) for row in basis for sign in (1, -1)
    )
    cross = matmul(code, transpose(query), 3)
    complement = tuple(
        tuple((left - right) % 3 for left, right in zip(a, b, strict=True))
        for a, b in zip(orthogonal, cross, strict=True)
    )
    check_split(code, complement, query, 3)

    def unshifted_discrepancy(x):
        return sum(lift_cubic(value) for value in (*x, *matvec(mixer, x, 3))) % 9

    for x in product(range(3), repeat=6):
        discrepancy = unshifted_discrepancy(x)
        for scalar in (1, 2):
            translated = tuple((value + scalar) % 3 for value in x)
            assert (unshifted_discrepancy(translated) - discrepancy) % 9 == 3 * scalar

    for offset in product(range(3), repeat=5):
        encoded_offset = matvec(complement, offset, 3)[:6]
        weighted = tuple(
            tuple(delta * entry % 3 for entry in row)
            for delta, row in zip(encoded_offset, mixer, strict=True)
        )
        quadratic = matmul(transpose(mixer), weighted, 3)
        translation = tuple(-sum(row) % 3 for row in quadratic)
        corrected = tuple(
            tuple((entry + (translation[i] if i == j else 0)) % 3 for j, entry in enumerate(row))
            for i, row in enumerate(quadratic)
        )
        assert corrected == transpose(corrected)
        assert matvec(corrected, (1,) * 6, 3) == (0,) * 6


def check_selected_three():
    retained_points = {(0, 0), (1, 0), (2, 0), (0, 1)}
    encoded_points = [point for point in product(range(3), repeat=2) if point not in retained_points]

    def encode(values):
        a, positive, negative, fourth, v = values
        b = 2 * (positive - negative)
        c = fourth - a
        d = 2 * (positive + negative) - a
        return tuple((a + b * x + c * y + d * x**2) % 3 for x, y in encoded_points) + (v, v)

    basis = tuple(tuple(int(i == j) for j in range(5)) for i in range(5))
    code = transpose(tuple(encode(point) for point in basis))
    check_gram(code, 3, -1)
    query = ((2, 0, 0, 1, 0), (2, 2, 2, 0, 0))
    domain = list(product(range(3), repeat=5))
    kernel = [point for point in domain if matvec(query, point, 3) == (0, 0)]
    assert len(kernel) == 27
    discrepancy = {
        point: sum(lift_cubic(value) for value in (*point, *encode(point))) % 9
        for point in domain
    }
    for x in domain:
        for h in kernel:
            shifted = tuple((a + b) % 3 for a, b in zip(x, h, strict=True))
            assert (discrepancy[shifted] - discrepancy[x] - discrepancy[h]) % 9 == 0


def fourier_weight_table(dimension, phase):
    domain = list(product(range(7), repeat=dimension))
    table = Counter()
    for frequency in domain:
        counts = Counter((phase(*x) - dot(x, frequency, 7)) % 7 for x in domain)
        coefficients = [0] * 4
        for j, k in product(range(7), repeat=2):
            exponent = (j - k) % 7
            coefficients[min(exponent, 7 - exponent)] += counts[j] * counts[k]
        table[tuple(coefficients)] += 1
    return table


def atanh_log_bounds(value):
    """Bound log(value) for 1 <= value <= 2 using a rational series."""
    assert 1 <= value <= 2
    z = (value - 1) / (value + 1)
    terms = 18
    lower = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    remainder = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z**2))
    return lower, lower + remainder


def log_bounds(value):
    exponent = 0
    while value > 2:
        value /= 2
        exponent += 1
    lower, upper = atanh_log_bounds(value)
    two_lower, two_upper = atanh_log_bounds(Fraction(2))
    return lower + exponent * two_lower, upper + exponent * two_upper


def entropy_bounds(table, dimension):
    cosines = (
        (Fraction(1), Fraction(1)),
        (Fraction("0.62348980185873"), Fraction("0.62348980185874")),
        (Fraction("-0.22252093395632"), Fraction("-0.22252093395631")),
        (Fraction("-0.90096886790242"), Fraction("-0.90096886790241")),
    )

    def polynomial(x):
        return 8 * x**3 + 4 * x**2 - 4 * x - 1

    for lower, upper in cosines[1:]:
        assert polynomial(lower) * polynomial(upper) < 0
    assert all(cosines[i][0] > cosines[i + 1][1] for i in range(3))

    entropy_lower = Fraction(0)
    entropy_upper = Fraction(0)
    denominator = 7 ** (2 * dimension)
    for coefficients, multiplicity in table.items():
        lower, upper = (
            sum(c * bounds[i] for c, bounds in zip(coefficients, cosines, strict=True)) / denominator
            for i in range(2)
        )
        assert 0 < lower <= upper < 1
        log_lower, _ = log_bounds(1 / upper)
        _, log_upper = log_bounds(1 / lower)
        entropy_lower += multiplicity * lower * log_lower
        entropy_upper += multiplicity * upper * log_upper

    log_seven_lower, log_seven_upper = log_bounds(Fraction(7))
    return entropy_lower / log_seven_upper, entropy_upper / log_seven_lower


def check_entropy():
    one = fourier_weight_table(1, lambda a: a**3)
    assert one == {
        (11, 10, 16, 12): 3,
        (13, 14, 6, 16): 3,
        (19, 12, 18, 0): 1,
    }
    check_gram(((2, 3), (3, -2)), 7, -1)
    two = fourier_weight_table(2, lambda x, y: -x**3 - y**3 - (2*x + 3*y)**3 - (3*x - 2*y)**3)
    assert two == {
        (357, 686, 672, 686): 9,
        (371, 644, 714, 672): 9,
        (371, 658, 672, 700): 12,
        (385, 728, 672, 616): 9,
        (413, 672, 574, 742): 3,
        (427, 784, 644, 546): 3,
        (469, 504, 742, 686): 3,
        (469, 630, 462, 840): 1,
    }

    one_lower, one_upper = entropy_bounds(one, 1)
    two_lower, two_upper = entropy_bounds(two, 2)
    assert Fraction("0.83522") < one_lower <= one_upper < Fraction("0.8353")
    assert Fraction("1.50669") < two_lower <= two_upper < Fraction("1.5068")
    assert 55 * one_upper + 6 * two_upper < 55
    assert Fraction(177, 232) > Fraction("0.7629")


def main():
    check_seven()
    check_three()
    check_translated_three()
    check_selected_three()
    check_entropy()
    print("Verified the copy codes, phase identities, and the rational Fourier entropy bounds.")


if __name__ == "__main__":
    main()
