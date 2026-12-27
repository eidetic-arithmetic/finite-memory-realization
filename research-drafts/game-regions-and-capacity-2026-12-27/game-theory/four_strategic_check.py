"""Exact interval and cube checks for the colored payoff array examples."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial


def dot(first, second):
    return sum(x * y for x, y in zip(first, second, strict=True))


def check_separate_models():
    local = (Fraction(-1, 8), Fraction(1, 4))
    tensor = (Fraction(-3, 8), Fraction(1, 2))
    reflected_tensor = tuple(-endpoint for endpoint in reversed(tensor))
    commuting = (Fraction(-3, 4), Fraction(3, 4))

    for body in (tensor, reflected_tensor):
        assert commuting[0] <= body[0] <= local[0]
        assert local[1] <= body[1] <= commuting[1]

    # A payoff of 1 forces the last row and the column to be unit endpoints.
    for column in (-1, 1):
        local_row = local[1] / column
        tensor_row = tensor[1] / column
        assert not (
            local[0] <= local_row <= local[1]
            and reflected_tensor[0] <= tensor_row <= reflected_tensor[1]
        )


def signed_permutations(dimension):
    return [
        (order, signs)
        for order in permutations(range(dimension))
        for signs in product((-1, 1), repeat=dimension)
    ]


def apply(matrix, point):
    order, signs = matrix
    return tuple(sign * point[index] for index, sign in zip(order, signs, strict=True))


def check_disjoint_caps(dimension):
    group = signed_permutations(dimension)
    vertex = tuple(Fraction(index + 1, 2 * dimension) for index in range(dimension))
    vertices = [apply(matrix, vertex) for matrix in group]
    assert len(set(vertices)) == 2**dimension * factorial(dimension)
    maximum = dot(vertex, vertex)
    second_maximum = max(dot(vertex, other) for other in vertices if other != vertex)
    threshold = (maximum + max(second_maximum, 0)) / 2
    assert maximum / 2 <= threshold < maximum

    # Each vertex has a unique supporting direction, and distinct cap
    # directions cannot have their average exceed the threshold on D.
    for left, right in combinations(vertices, 2):
        assert dot(left, right) < maximum
        for point in vertices:
            assert dot(left, point) + dot(right, point) <= 2 * threshold

    remaining_vertices = [point for point in vertices if dot(vertex, point) <= threshold]
    assert len(remaining_vertices) == len(group) - 1

    # For every maximal proper subset of the orbit, find a common
    # symmetry moving the entire subset into the cut body.
    for omitted in vertices:
        matrix = next(matrix for matrix in group if apply(matrix, omitted) == vertex)
        assert all(
            dot(vertex, apply(matrix, point)) <= threshold
            for point in vertices
            if point != omitted
        )
        opponent = tuple(Fraction((-1)**index, dimension) for index in range(dimension))
        assert all(
            dot(apply(matrix, point), apply(matrix, opponent)) == dot(point, opponent)
            for point in vertices
        )


if __name__ == "__main__":
    check_separate_models()
    for dimension in (2, 3):
        check_disjoint_caps(dimension)
    print("Colored interval arrays and signed-permutation caps passed exact checks.")
