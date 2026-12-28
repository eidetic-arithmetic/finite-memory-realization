"""Exact regressions for the tensor-grid proofs. No asymptotic inference."""
from itertools import product
from fractions import Fraction


def span(vectors):
    values = {0}
    for v in vectors:
        values |= {x ^ v for x in values}
    return values


def tensor(x, y, d):
    return sum(y << (d * j) for j in range(d) if x >> j & 1)


def lines(d):
    vectors = range(1 << d)
    flags = range(1, 1 << d, 2)
    answers = []
    for a, b in product(flags, repeat=2):
        row = {tensor(a, y, d) for y in vectors}
        col = {tensor(x, b, d) for x in vectors}
        v = tensor(a, b, d)
        assert row & col == {0, v} and v & 1
        answers.append(v)
    assert len(span(answers)) == 1 << (d * d)
    if d <= 3:
        weights = [sum((v & z).bit_count() % 2 for v in answers)
                   for z in range(1, 1 << (d * d))]
        assert 4 * min(weights) == len(answers)
    return len(answers)


def rank_budget():
    assert Fraction(499, 100)**2 / 2 > 12
    assert Fraction(79, 100)**2 / 2 > Fraction(18, 100)
    r = Fraction(74, 100)
    assert 8 * r**2 > 4 * r * (2-r)
    assert Fraction(1, 12) + Fraction(9, 10) < 1


def affine_basis_test():
    # Test row-preserving maps in dimension three via basis restrictions.
    # All B_i are invertible on a two-dimensional second factor.
    matrices = [(0, x, y, x ^ y) for x in (1, 2, 3)
                for y in (1, 2, 3) if x != y]
    count = 0
    for maps in product(matrices, repeat=3):
        images = [sum(tensor(1 << i, maps[i][v], 3) for i in range(3))
                  for v in (1, 2, 3)]
        simple = {tensor(x, y, 3) for x in range(1, 8) for y in range(1, 4)}
        assert all(z in simple for z in images) == (len(set(maps)) == 1)
        count += 1
    return count


if __name__ == "__main__":
    rank_budget()
    print(sum(lines(d) for d in (2, 3, 4)), "tensor flag pairs and",
          affine_basis_test(), "basis-map triples passed")
