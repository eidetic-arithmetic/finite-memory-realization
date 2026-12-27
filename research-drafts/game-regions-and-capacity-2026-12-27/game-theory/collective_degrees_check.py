"""Exact finite checks for collective-degrees.tex."""

from fractions import Fraction as Q
from itertools import product


def dot(left, right):
    return sum(x * y for x, y in zip(left, right, strict=True))


def add(left, right):
    return tuple(x + y for x, y in zip(left, right, strict=True))


def scale(factor, vector):
    return tuple(factor * x for x in vector)


def arc(t):
    return t, t*t, t**3


def check_grid():
    D = 64
    apex = Q(7, 3)
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    samples = [arc(apex)]
    for n, v, j, sign in product(range(8, 12), basis, range(4), (-1, 1)):
        r = Q(1, 2**n)
        assert D*r <= Q(1, 4)
        t = (apex // r**2 - j) * r**2
        x = arc(t)
        tangent = add(v, scale(-dot(x, v)/dot(x, x), x))
        assert dot(x, tangent) == 0 and dot(tangent, tangent) <= 1
        point = add(scale(1-r*r, x), scale(sign*r, tangent))
        point = add(point, scale(r*r/(8*D), v))
        samples.append(point)
        assert dot(point, point) < dot(x, x)
        off = add(point, scale(-1, x))
        assert dot(off, off) <= 4*r*r
        for u in (apex, apex+r*r, Q(5, 2), Q(3)):
            p = arc(u)
            gap = dot(p, p) - dot(p, point)
            assert gap >= (1-D*r)*(u-t) + 3*r*r/4
            assert gap >= (u-apex)/2

    # At the exceptional price the arc endpoint is visible. The recovery
    # functional is exact even on this list with just the apex adjoined.
    recovered = []
    for u in (Q(1), Q(2), apex, Q(5, 2), Q(3)):
        p = arc(u)
        h = max(dot(p, item) for item in samples)
        recovered.append(u + 2*min(0, h-dot(p, p)))
    assert max(recovered) == apex
    assert max(dot(x, y) for x in samples for y in samples) == sum(
        apex**(2*j) for j in range(1, 4)
    )


def check_digits():
    for bits in product((0, 1), repeat=8):
        weights = [Q(1, 4 ** (n + 1)) for n in range(len(bits))]
        value = sum(weight * bit for weight, bit in zip(weights, bits, strict=True))
        # At every bit, allow the entire unknown infinite tail interval.
        possible_remainders = [value, value + weights[-1] / 3]
        for bit, weight in zip(bits, weights, strict=True):
            decoded = [int(remainder > 2 * weight / 3) for remainder in possible_remainders]
            assert decoded == [bit, bit]
            possible_remainders = [
                remainder - bit * weight for remainder in possible_remainders
            ]
        assert Q(7, 3) <= Q(7, 3) + value <= Q(8, 3)
        assert Q(7, 3) <= Q(8, 3) - value <= Q(8, 3)


def rank(rows):
    if not rows:
        return 0
    matrix = [list(map(Q, row)) for row in rows]
    pivot_row = 0
    for column in range(len(matrix[0])):
        pivot = next(
            (index for index in range(pivot_row, len(matrix)) if matrix[index][column]),
            None,
        )
        if pivot is None:
            continue
        matrix[pivot_row], matrix[pivot] = matrix[pivot], matrix[pivot_row]
        for index in range(pivot_row + 1, len(matrix)):
            factor = matrix[index][column] / matrix[pivot_row][column]
            matrix[index] = list(add(matrix[index], scale(-factor, matrix[pivot_row])))
        pivot_row += 1
    return pivot_row


def check_rowspaces():
    e1, e2, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    diagonal = add(e1, e2)
    subspaces = ((e1,), (e2,), (e3,), (e1, e2), (e1, e2, e3), (diagonal,))
    readings = (
        ((), set()),
        ((e1, e2), {0, 1, 3, 5}),
        ((diagonal, e3), {2, 5}),
        ((e1, e2, e3), set(range(len(subspaces)))),
    )
    for rows, expected in readings:
        visible = {
            index for index, basis in enumerate(subspaces)
            if rank(rows + basis) == rank(rows)
        }
        assert visible == expected

    # A reading can act nontrivially on a coordinate line whose
    # accumulator normal is excluded from the reading's rowspace.
    assert dot(diagonal, e1) == 1 and rank((diagonal, e1)) == 2


if __name__ == "__main__":
    check_grid()
    check_digits()
    check_rowspaces()
    print("Moving tangent grids, recovery, team optimum, digits and rowspace checks passed.")
