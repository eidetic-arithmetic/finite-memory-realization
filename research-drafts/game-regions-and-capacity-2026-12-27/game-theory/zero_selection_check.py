#!/usr/bin/env python3
"""Check the finite payoff identities and payoff separation over rationals."""

from fractions import Fraction
from itertools import product


def dot(left, right):
    return sum(x * y for x, y in zip(left, right, strict=True))


def mix(base, recommendation, mass):
    return tuple(
        (1 - mass) * left + mass * right
        for left, right in zip(base, recommendation, strict=True)
    )


def unit(dimension, coordinate):
    return tuple(int(index == coordinate) for index in range(dimension))


# These rational values instantiate the algebraic anchor conditions.
ANCHOR = (Fraction(1, 2), Fraction(1, 3), Fraction(2, 5))
TIE = Fraction(1, 6)
SECOND_MOMENT = dot(ANCHOR, ANCHOR) + TIE
TENT = Fraction(2, 3)
GAMMA = TIE / TENT
DELTA = Fraction(1, 64)
UNIFORM = (Fraction(1, 3),) * 3
PURE = tuple(unit(3, index) for index in range(3))
CYCLIC = ((1, -5, 4), (4, 1, -5), (-5, 4, 1))


def cyclic(row, column):
    return TIE * sum(
        row[i] * CYCLIC[i][j] * column[j] for i, j in product(range(3), repeat=2)
    )


def unpack_probability(first_two):
    return (*first_two, 1 - sum(first_two))


def row_action(x, r, f, d, p):
    return (*x, r, *f, d, *p[:2])


def col_action(y, s, h, q):
    return (*y, s, h, *q[:2])


ROW_ANCHOR = row_action(ANCHOR, SECOND_MOMENT, ANCHOR, TENT, UNIFORM)
COL_ANCHOR = col_action(ANCHOR, SECOND_MOMENT, TENT, UNIFORM)


def base_utilities(row, column):
    x, r, f, d = row[:3], row[3], row[4:7], row[7]
    y, s, h = column[:3], column[3], column[4]
    p, q = unpack_probability(row[8:]), unpack_probability(column[5:])
    return (
        cyclic(p, q) - r - s + GAMMA * h + 2 * dot(x, y),
        cyclic(q, p) - r - s + GAMMA * d + 2 * dot(f, y),
    )


def join(base, anchor, face, mass):
    t, height = face
    return (mix(base, anchor, mass), mass, mass * t, mass * height)


def row_strategy(base, face=(0, 0), mass=0):
    return join(base, ROW_ANCHOR, face, mass)


def col_strategy(base, face=(0, 0), mass=0):
    return join(base, COL_ANCHOR, face, mass)


def utilities(row, column):
    mean_row, alpha, t, l = row
    mean_col, beta, z, k = column
    offset = TIE * alpha * beta - DELTA**2 * (beta * l + alpha * k - 2 * t * z)
    return tuple(value + offset for value in base_utilities(mean_row, mean_col))


def shift(value):
    return (ANCHOR[0] + DELTA * value, *ANCHOR[1:])


def simulated_utilities(base_row, base_col, row_face, col_face, alpha, beta):
    t, l = row_face
    z, k = col_face
    scores = []
    for epsilon, eta, lam in product((-1, 1), repeat=3):
        left = shift(epsilon * t - Fraction(eta, 2) * l + lam)
        right = shift(epsilon * z + eta - Fraction(lam, 2) * k)
        for pure in PURE:
            row = row_action(left, SECOND_MOMENT, left, TENT, pure)
            col = col_action(right, SECOND_MOMENT, TENT, pure)
            scores.append(base_utilities(mix(base_row, row, alpha), mix(base_col, col, beta)))
    return tuple(sum(entries) / len(scores) for entries in zip(*scores, strict=True))


def support_scores(opponent, start):
    return tuple(
        (cyclic(PURE[(start + step) % 3], opponent) - TIE) / (3 * TIE)
        for step in range(3)
    )


def check_cyclic_game():
    assert CYCLIC[0][0] * CYCLIC[1][1] - CYCLIC[0][1] * CYCLIC[1][0] == 21
    for start in range(3):
        end = (start + 1) % 3
        third = (start + 2) % 3
        assert cyclic(PURE[start], PURE[start]) == TIE
        assert cyclic(PURE[start], UNIFORM) == cyclic(UNIFORM, PURE[start]) == 0
        assert support_scores(PURE[start], start) == (0, 1, -2)
        assert support_scores(PURE[end], start) == (-2, 0, 1)
        boundary = mix(PURE[start], PURE[end], Fraction(3, 4))
        assert support_scores(boundary, start) == (
            Fraction(-3, 2), Fraction(1, 4), Fraction(1, 4)
        )
        assert {third, start} != {start, end}


ROW_FACES = (
    (0, Fraction(1, 16)),
    (Fraction(1, 2), Fraction(9, 32)),
    (Fraction(3, 4), Fraction(9, 16)),
    (1, 1),
)
COL_FACES = tuple((z, z**2) for z in (0, Fraction(1, 2), Fraction(3, 4), 1))


def row_at(x, probability=UNIFORM):
    image = tuple((1 + 2 * value) / 4 for value in map(Fraction, x))
    return row_action(x, dot(x, x), image, 0, probability)


def col_at(y, probability=UNIFORM):
    return col_action(y, dot(y, y), 0, probability)


def check_payoffs_and_deviations():
    base_row = row_at((Fraction(1, 5), Fraction(8, 9), Fraction(1, 2)), PURE[0])
    base_col = col_at((Fraction(4, 5), Fraction(2, 7), Fraction(2, 3)), PURE[1])
    masses = (0, Fraction(1, 5), Fraction(3, 4), 1)
    for row_face, col_face, alpha, beta in product(ROW_FACES, COL_FACES, masses, masses):
        t, l = row_face
        z, k = col_face
        defect = l + k - 2 * t * z
        assert defect == l - t**2 + k - z**2 + (t - z)**2 >= 0
        row = row_strategy(base_row, row_face, alpha)
        col = col_strategy(base_col, col_face, beta)
        assert utilities(row, col) == simulated_utilities(
            base_row, base_col, row_face, col_face, alpha, beta
        )

        row_rec = row_strategy(base_row, row_face, 1)
        col_rec = col_strategy(base_col, col_face, 1)
        assert utilities(row_rec, col_rec) == (-DELTA**2 * defect,) * 2
        y = col[0][:3]
        f = row[0][4:7]
        row_gain = utilities(row_strategy(row_at(y)), col)[0] - utilities(row_rec, col)[0]
        col_gain = utilities(row, col_strategy(col_at(f)))[1] - utilities(row, col_rec)[1]
        y_difference = tuple(value - anchor for value, anchor in zip(y, ANCHOR, strict=True))
        f_difference = tuple(value - anchor for value, anchor in zip(f, ANCHOR, strict=True))
        assert row_gain == (1 - beta) * TIE + dot(y_difference, y_difference) + DELTA**2 * beta * defect
        assert col_gain == (1 - alpha) * TIE + dot(f_difference, f_difference) + DELTA**2 * alpha * defect
        assert row_gain >= 0 and (beta == 1 or row_gain > 0)
        assert col_gain >= 0 and (alpha == 1 or col_gain > 0)


def rank(vectors):
    basis = {}
    for vector in vectors:
        remainder = list(map(Fraction, vector))
        for index, coefficient in enumerate(remainder):
            if not coefficient:
                continue
            if index not in basis:
                basis[index] = [value / coefficient for value in remainder]
                break
            remainder[index:] = [
                value - coefficient * pivot
                for value, pivot in zip(remainder[index:], basis[index][index:], strict=True)
            ]
    return len(basis)


def probe_rank(mean_dimension, probe):
    dimension = mean_dimension + 3

    def signature(coordinates):
        return probe((coordinates[:mean_dimension], *coordinates[mean_dimension:]))

    offset = signature((0,) * dimension)
    return rank(
        tuple(value - baseline for value, baseline in zip(
            signature(unit(dimension, coordinate)), offset, strict=True
        ))
        for coordinate in range(dimension)
    )


def check_payoff_separation():
    origin = (0, 0, 0)
    points = (origin, *PURE)
    row_base = [row_strategy(row_at(x)) for x in points]
    col_base = [col_strategy(col_at(y)) for y in points]
    row_base.extend(row_strategy(row_at(origin, pure)) for pure in PURE)
    col_base.extend(col_strategy(col_at(origin, pure)) for pure in PURE)
    row_tests = row_base + [row_strategy(ROW_ANCHOR, face, 1) for face in ROW_FACES]
    col_tests = col_base + [col_strategy(COL_ANCHOR, face, 1) for face in COL_FACES]

    assert probe_rank(10, lambda row: [v for c in col_base for v in utilities(row, c)]) == 10
    assert probe_rank(7, lambda col: [v for r in row_base for v in utilities(r, col)]) == 7
    assert probe_rank(10, lambda row: [v for c in col_tests for v in utilities(row, c)]) == 13
    assert probe_rank(7, lambda col: [v for r in row_tests for v in utilities(r, col)]) == 10


if __name__ == "__main__":
    check_cyclic_game()
    check_payoffs_and_deviations()
    check_payoff_separation()
    print("Zero-selection payoff, support, and reduction checks passed.")
