"""Exact finite checks for the eight-qutrit construction."""
from fractions import Fraction
from itertools import combinations, product


FIELD = range(3)
MIXER = ((1, 1, 1), (1, -1, 0), (1, 1, -1))
INPUT_SCALES = (1, 1, -1)
OUTPUT_SCALES = (1, -1, 1)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right)) % 3


def matvec(matrix, vector):
    return tuple(dot(row, vector) for row in matrix)


def transpose(matrix):
    return tuple(zip(*matrix))


def scale(scales, vector):
    return tuple(s * v % 3 for s, v in zip(scales, vector))


def inverse_mix(vector):
    return scale(
        INPUT_SCALES,
        matvec(transpose(MIXER), scale(OUTPUT_SCALES, vector)),
    )


def add(left, right):
    return tuple((a + b) % 3 for a, b in zip(left, right))


def cubic(value):
    return value**3 % 9


def check_weyl_pullback():
    vectors = list(product(FIELD, repeat=3))
    for vector in vectors:
        assert inverse_mix(matvec(MIXER, vector)) == vector
        assert matvec(MIXER, inverse_mix(vector)) == vector

    for position, momentum in product(vectors, repeat=2):
        pulled_position = inverse_mix(position)
        pulled_momentum = matvec(transpose(MIXER), momentum)
        for vector in vectors:
            mixed = matvec(MIXER, vector)
            output_phase = dot(momentum, add(mixed, scale((2,) * 3, position)))
            input_phase = dot(
                pulled_momentum, add(vector, scale((2,) * 3, pulled_position))
            )
            assert input_phase == output_phase
            assert add(mixed, position) == matvec(
                MIXER, add(vector, pulled_position)
            )

    for position, momentum in product(FIELD, repeat=2):
        assert inverse_mix((position, 0, 0)) == scale(INPUT_SCALES, (position,) * 3)
        assert matvec(transpose(MIXER), (momentum, 0, 0)) == (momentum,) * 3


def circuit_column(input_word):
    """Output positions and ninth-root exponents, with common modulus 1/sqrt(3)."""
    z, a, b = matvec(MIXER, input_word[:3])
    w = input_word[3]
    return {
        (z,) + inverse_mix((w, u, b)): (cubic(a) + 3 * a * (b + u)) % 9
        for u in FIELD
    }


def ninth_root_sum_is_zero(exponents):
    counts = [0] * 9
    for exponent in exponents:
        counts[exponent % 9] += 1
    # The minimal polynomial is 1 + X^3 + X^6.
    return all(counts[i] == counts[i + 3] == counts[i + 6] for i in FIELD)


def check_circuit():
    columns = [circuit_column(word) for word in product(FIELD, repeat=4)]
    assert len(columns) == 81 and all(len(column) == 3 for column in columns)
    for left, right in combinations(columns, 2):
        exponents = (left[row] - right[row] for row in left.keys() & right.keys())
        assert ninth_root_sum_is_zero(exponents)


def check_phase():
    for x, a in product(FIELD, repeat=2):
        assert cubic(x + 3) == cubic(x)
        assert (cubic(x + a) - cubic(x)) % 9 == (
            cubic(a) + 3 * (a * x**2 + a**2 * x)
        ) % 9

    for x, a, b, c in product(FIELD, repeat=4):
        steps = (a, b, c)
        derivative = sum(
            (-1) ** (3 - sum(mask)) * cubic(x + sum(i * j for i, j in zip(mask, steps)))
            for mask in product((0, 1), repeat=3)
        )
        assert derivative % 9 == 6 * a * b * c % 9


def word(left, matrix):
    return left + matvec(transpose(matrix), left)


def entrywise(left, right):
    return tuple(a * b % 3 for a, b in zip(left, right))


def check_systematic_codes():
    checked = 0
    coefficients = tuple(product(FIELD, repeat=2))
    for a, b, c, d in product(FIELD, repeat=4):
        matrix = ((a, b), (c, d))
        if (dot(matrix[0], matrix[0]), dot(matrix[0], matrix[1]),
                dot(matrix[1], matrix[1])) != (2, 0, 2):
            continue
        checked += 1
        code = {word(left, matrix) for left in coefficients}
        assert len(code) == 9
        assert all(dot(left, right) == 0 for left, right in product(code, repeat=2))

        pair_count = 0
        for u in coefficients:
            encoded = word(u, matrix)
            test = tuple(
                tuple(matrix[i][j] * (u[i] - encoded[2 + j]) % 3 for j in range(2))
                for i in range(2)
            )
            count = 0
            for v in coefficients:
                coordinate_product = entrywise(encoded, word(v, matrix))
                in_code = coordinate_product in code
                assert in_code == (matvec(transpose(test), v) == (0, 0))
                assert in_code == all(dot(coordinate_product, z) == 0 for z in code)
                count += in_code
            image = {matvec(transpose(test), v) for v in coefficients}
            assert count * len(image) == len(code)
            pair_count += count
        assert Fraction(pair_count, len(code)**2) <= Fraction(23, 27)
    assert checked == 8
    return checked


if __name__ == "__main__":
    check_weyl_pullback()
    check_circuit()
    check_phase()
    codes = check_systematic_codes()
    print(f"Verified the mixer, all 81 circuit columns, the ninth-root phase, and {codes} systematic codes.")
