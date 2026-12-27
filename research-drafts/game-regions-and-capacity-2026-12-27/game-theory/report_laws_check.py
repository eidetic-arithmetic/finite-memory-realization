"""Exact finite checks for the affine-space public report theorem."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import lcm


def basis(letter, size):
    return tuple(int(i == letter) for i in range(size))


def difference(upper_left, upper_right, lower_left, lower_right):
    return tuple(a - b - c + d for a, b, c, d in
                 zip(upper_left, upper_right, lower_left, lower_right, strict=True))


def transpose(table):
    return tuple(zip(*table, strict=True))


def flagged_table(answers, left, right, labels):
    return tuple(tuple(labels[int(a == left)][int(b == right)] for b in answers)
                 for a in answers)


def table_mean(lottery, answers, size):
    return tuple(tuple(tuple(sum(weight for table, weight in lottery.items()
                                 if table[a][b] == i)
                             for i in range(size)) for b in answers) for a in answers)


def lottery_check():
    """Use a quotient direction of mass three and both signs of a rectangle."""
    size = 8
    answers = range(3)
    cells = list(product(answers, repeat=2))
    scale = Q(1, 256)
    origin = (Q(1, size),) * size
    rectangle = (1, 1, -1, -1, 0, 0, 0, 0)
    quotient = (0, 0, 0, 0, 1, 2, -1, -2)
    marginal = (0, 1, -1)
    joint = ((0, 0, 0), (0, 3, -2), (0, -2, 1))
    target = tuple(tuple(tuple(
        origin[i] + scale * ((2 + joint[a][b]) * rectangle[i]
                             + (1 + marginal[a] + marginal[b]) * quotient[i])
        for i in range(size)) for b in answers) for a in answers)

    lottery = Counter()
    positive = ((1, 2), (3, 0))
    negative = tuple(row[::-1] for row in positive)
    for a, b in product(answers[1:], repeat=2):
        mixed = difference(target[a][b], target[a][0], target[0][b], target[0][0])
        weight = mixed[0]
        assert mixed == tuple(weight * value for value in rectangle)
        labels = positive if weight > 0 else negative
        lottery[flagged_table(answers, a, b, labels)] += abs(weight)

    mean = table_mean(lottery, answers, size)
    residual = tuple(tuple(tuple(x - y for x, y in zip(target[a][b], mean[a][b], strict=True))
                           for b in answers) for a in answers)
    for axis in range(2):
        for answer in answers[1:]:
            a, b = (answer, 0) if axis == 0 else (0, answer)
            for i in range(size - 1):
                weight = residual[a][b][i] - residual[0][0][i]
                inactive, active = (size - 1, i) if weight > 0 else (i, size - 1)
                labels = ((inactive, inactive), (active, active))
                if axis == 1:
                    labels = transpose(labels)
                lottery[flagged_table(answers, answer, answer, labels)] += abs(weight)

    mean = table_mean(lottery, answers, size)
    for i in range(size):
        weight = target[0][0][i] - mean[0][0][i]
        assert weight > 0
        lottery[((i,) * len(answers),) * len(answers)] = weight
    assert sum(lottery.values()) == 1
    assert table_mean(lottery, answers, size) == target

    symmetric = Counter()
    for table, weight in lottery.items():
        if weight:
            symmetric[table] += weight / 2
            symmetric[transpose(table)] += weight / 2
    assert table_mean(symmetric, answers, size) == target

    # Check exact transpose-orbit counts with two fixed residues.
    order = 2 * lcm(*(weight.denominator for weight in symmetric.values()))
    constant = ((0,) * len(answers),) * len(answers)
    counts = {table: int(weight * order) for table, weight in symmetric.items()}
    counts[constant] -= 2
    representatives = []
    for table, count in counts.items():
        flipped = transpose(table)
        if flipped == table:
            assert count >= 0 and count % 2 == 0
            representatives.extend([table] * (count // 2))
        elif table < flipped:
            assert count == counts[flipped]
            representatives.extend([table] * count)
    assert len(representatives) == order // 2 - 1
    coloring = [constant, *representatives, constant,
                *(transpose(table) for table in reversed(representatives))]
    assert all(coloring[-s] == transpose(coloring[s]) for s in range(order))
    assert Counter(coloring) == {table: int(order * weight)
                                 for table, weight in symmetric.items()}
    assert all(sum(target[a][b]) == 1 for a, b in cells)
    return len(symmetric), order


def quotient_check():
    """Compare averaging and reporting against a letter-dependent NS table."""
    constant = ((7, 7), (7, 7))
    mixed = ((1, 2), (3, 0))
    unary = ((4, 4), (7, 7))
    reversed_mixed = tuple(row[::-1] for row in mixed)
    coloring = (constant, mixed, unary, reversed_mixed, constant,
                transpose(reversed_mixed), transpose(unary), transpose(mixed))
    order = len(coloring)
    actual = [Q(0)] * 8
    mean_table = [[Q(0)] * 2 for _ in range(2)]

    for s, t in product(range(order), repeat=2):
        p = Q(s + 1, order + 1)
        q = Q((3 * t) % order + 1, order + 1)
        overlap = max(Q(0), p + q - 1) if (s + t) % 3 == 0 else min(p, q)
        coupling = ((1 - p - q + overlap, q - overlap),
                    (p - overlap, overlap))
        assert min(value for row in coupling for value in row) >= 0
        assert sum(coupling[1]) == p
        assert coupling[0][1] + coupling[1][1] == q
        table = coloring[(t - s) % order]
        for a, b in product(range(2), repeat=2):
            mean_table[a][b] += coupling[a][b] / order**2
            actual[table[a][b]] += coupling[a][b] / order**2

    averaged = [Q(0)] * 8
    for table in coloring:
        for a, b in product(range(2), repeat=2):
            averaged[table[a][b]] += mean_table[a][b] / order
    variation = tuple(x - y for x, y in zip(actual, averaged, strict=True))
    rectangle = (1, 1, -1, -1, 0, 0, 0, 0)
    assert variation[0] != 0
    assert variation == tuple(variation[0] * value for value in rectangle)
    return order**2


def restricted_margin_check():
    """Check the endpoint mismatch payment with two internal vertex labels."""
    vertices = ((0, 0), (1, 0), (Q(1, 2), 1), (Q(1, 2), -1))
    center = (Q(1, 2), 0)
    references = (*vertices[:2], center, center)
    responses = list(product(range(4), repeat=2))
    prices = [price for price in product(range(-3, 4), repeat=2) if any(price)]
    margin = Q(1, 32)

    def payment(a, b):
        if a == b:
            return vertices[a]
        if a < 2 and b < 2:
            return center
        return tuple(Q(x + y, 2) for x, y in zip(references[a], references[b], strict=True))

    for alice, bob in product(responses, repeat=2):
        pay = tuple(sum((payment(a, b)[i] for a, b in product(alice, bob)), Q(0)) / 4
                    for i in range(2))
        disagreements = sum(a != b for a, b in zip(alice, bob, strict=True))
        for t, s in prices:
            maximum = max(t*x + s*y for x, y in vertices)
            assert maximum - (t*pay[0] + s*pay[1]) >= margin * (abs(t) + abs(s)) * disagreements
    return len(responses)**2 * len(prices)


def checkerboard_check():
    """Complete a nonzero minor and scan symmetric diagonals for three sign patterns."""
    size = 5
    letters = range(size)
    vectors = [basis(i, size) for i in letters]
    indices = range(3)
    completions = [(i, j) for i, j in product(indices, repeat=2) if i == 2 or j == 2]
    upper_indices = list(combinations_with_replacement(indices, 2))
    checked = 0
    for a, b, c, d in [(0, 1, 2, 3), (0, 0, 2, 3), (0, 1, 2, 2)]:
        corner = ((a, c), (d, b))
        direction = difference(vectors[a], vectors[c], vectors[d], vectors[b])

        def valid(table):
            for i, j in product((1, 2), repeat=2):
                rectangle = difference(vectors[table[i][j]], vectors[table[i][0]],
                                       vectors[table[0][j]], vectors[table[0][0]])
                if rectangle not in (direction, tuple(-v for v in direction), (0,) * size):
                    return False
            return True

        completions_found = 0
        for extra in product(letters, repeat=len(completions)):
            table = [[a, c, 0], [d, b, 0], [0, 0, 0]]
            for (i, j), value in zip(completions, extra, strict=True):
                table[i][j] = value
            if valid(table):
                rows = [0 if table[i][0] == a else 1 for i in indices]
                columns = [0 if table[0][j] == a else 1 for j in indices]
                assert all(table[i][j] == corner[rows[i]][columns[j]]
                           for i, j in product(indices, repeat=2))
                completions_found += 1
            checked += 1
        assert completions_found == 4

        repeated = a if a == b else c if c == d else None
        nonconstant_found = 0
        for values in product(letters, repeat=len(upper_indices)):
            if len({v in (a, b) for v in values}) == 1:
                continue
            table = [[0] * 3 for _ in indices]
            for (i, j), value in zip(upper_indices, values, strict=True):
                table[i][j] = table[j][i] = value
            if valid(table):
                assert repeated is not None
                assert all((table[i][i] in (a, b)) != (repeated in (a, b)) for i in indices)
                nonconstant_found += 1
            checked += 1
        assert bool(nonconstant_found) == (repeated is not None)
    return checked


def coupling_check():
    grid = [Q(i, 32) for i in range(33)]
    for p, q in product(grid, repeat=2):
        low = 1 - p - q + 2 * max(0, p + q - 1)
        high = 1 - p - q + 2 * min(p, q)
        independent = p*q + (1-p)*(1-q)
        assert low == abs(p + q - 1)
        assert high == 1 - abs(p - q)
        assert independent == high - high**2 / 2 + low**2 / 2
        correction = (high - low)**2 / (2 * (1 - low)) if low < 1 else 0
        assert independent <= high - correction
    return len(grid)**2


if __name__ == "__main__":
    print("Whole tables and exact cyclic counts", lottery_check())
    print("Nonsignalling letter pairs", quotient_check())
    print("Endpoint mismatch support inequalities", restricted_margin_check())
    print("Checkerboard completions and symmetric tables", checkerboard_check())
    print("Exact coupling intervals", coupling_check())
