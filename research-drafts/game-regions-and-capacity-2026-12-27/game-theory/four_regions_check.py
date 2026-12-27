"""Exact checks on the two versions of G3, boundary charts, and rectangles."""

from fractions import Fraction as Q
from itertools import product


def field_test(degree, polynomial):
    """Elements of F_2^degree as binary polynomial residues."""
    size = 2**degree
    field = range(size)
    questions = list(product(field, repeat=2))

    def mul(x, y):
        result = 0
        while y:
            if y & 1:
                result ^= x
            x <<= 1
            if x & size:
                x ^= polynomial
            y >>= 1
        return result

    assert all(len({mul(x, y) for y in field}) == size for x in range(1, size))
    values = [[mul(a, d) ^ mul(b, c) for c, d in questions] for a, b in questions]
    for i, j in product(range(size**2), repeat=2):
        assert values[i][j] == values[j][i]
        for flip in [0, 1]:
            target = values[i][j] ^ (flip if i == j else 0)
            outcomes = [x ^ target for x in field]
            assert sorted(outcomes) == list(field)
            if i == j:
                assert all((x != y) == bool(flip) for x, y in enumerate(outcomes))
    for mask in range(1, size):
        rows = [[(-1)**((mask & v).bit_count()) for v in row] for row in values]
        for i, row in enumerate(rows):
            for j in range(i + 1):
                value = sum(x*y for x, y in zip(row, rows[j], strict=True))
                assert value == size**2 * (i == j)
    # An explicit deterministic response on one side leaves pointwise best
    # responses on the other. Check the maxima exhaustively for the first field.
    if size == 2:
        for flip in [0, 1]:
            best = 0
            for response in product(field, repeat=len(questions)):
                success = sum(max(sum((a ^ b) == (row[j] ^ (flip if i == j else 0))
                                      for j, b in enumerate(response))
                                  for a in field)
                              for i, row in enumerate(values))
                best = max(best, success)
            assert best <= size**4 * (Q(1, size) + Q(size-1+flip, size**2))
    return (size-1) * len(questions) * (len(questions)+1) // 2


def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for head in range(total+1):
        for suffix in compositions(total-head, length-1):
            yield (head,) + suffix


def chart_test():
    total = 0
    for d in [1, 2, 3, 4]:
        eps = Q(1, 128)
        for numerators in compositions(13, d+1):
            point = [Q(i, 13) for i in numerators]
            zero = point.index(max(point))
            origin = [(i // eps)*eps if j != zero else Q(0)
                      for j, i in enumerate(point)]
            origin[zero] = 1-sum(origin)
            assert origin[zero] >= Q(1, d+1)
            assert all(0 <= point[i]-u < eps for i, u in enumerate(origin) if i != zero)
            for z in [0, Q(3, 5), 2]:
                for mix in [0, Q(1, 4), Q(1, 2)]:
                    perturbed = [u+eps*(z if i != zero else -d*z)/(1-mix)
                                 for i, u in enumerate(origin)]
                    assert min(perturbed) >= 0 and sum(perturbed) == 1
                    assert all(v > 0 or u == 0
                               for u, v in zip(origin, perturbed, strict=True))
                    paid = [mix*Q(1, d+1)+(1-mix)*v for v in perturbed]
                    assert sum(paid) == 1 and (mix == 0 or min(paid) > 0)
                    total += 1
    return total


def rectangle_test():
    vertices = [tuple(int(a == i) for i in range(3)) for a in range(3)]
    count = 0
    for a, b, c, d in product(vertices, repeat=4):
        delta = tuple(x-y-z+t for x, y, z, t in zip(a, b, c, d, strict=True))
        assert sum(max(x, 0) for x in delta) <= 2
        if any(delta):
            assert delta != tuple(delta[0]*k for k in (1, 2, -3))
            count += 1
    return count


if __name__ == "__main__":
    print("Character row pairs", sum(field_test(*s) for s in [(1, 3), (2, 7), (3, 11)]))
    print("Boundary payments", chart_test())
    print("Nonzero rectangles", rectangle_test())
