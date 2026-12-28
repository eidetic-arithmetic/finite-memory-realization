"""Exact small binary checks for Signed-Comparison and Logical-Selectors.

These tests concern finite identities, not the large-plane existence proof.
Run with python3 verify_signed_selectors.py.
"""
from fractions import Fraction
from itertools import product


def span(rows):
    result = {0}
    for row in rows:
        result |= {x ^ row for x in result}
    return frozenset(result)


def dimension(space):
    n = len(space)
    assert n and not n & (n - 1)
    return n.bit_length() - 1


def subspaces(n):
    seen = {span([])}
    pending = list(seen)
    while pending:
        space = pending.pop()
        yield space
        for v in range(1, 1 << n):
            if v not in space:
                extended = space | {x ^ v for x in space}
                if extended not in seen:
                    pending.append(extended)
                    seen.add(extended)


def cycle():
    # Two coordinates at each vertex. Distinct coordinates on horizontal
    # and vertical edges. Local form is the alternating swap matrix.
    columns = []
    for vertex in range(4):
        for axis in (0, 1):
            neighbour = vertex ^ (1 << axis)
            columns.append((1 << (2 * vertex + 1 - axis)) ^
                           (1 << (2 * neighbour + axis)))
    assert dimension(span(columns)) == 6
    assert all(column.bit_count() % 2 == 0 for column in columns)


def annihilator(space, n):
    return {x for x in range(1 << n)
            if all((x & y).bit_count() % 2 == 0 for y in space)}


def quotient_tests():
    # Two binary two-dimensional blocks. Enumerate every nested pair
    # K <= W and every maximizing cut with k=1. Check the exact dual
    # supported-rank identity including cuts that are not unique.
    lattice = list(subspaces(4))
    assert len(lattice) == 67
    masks = (0, 3, 12, 15)
    blocks = {m: {x for x in range(16) if x & m == x} for m in masks}
    count = 0
    for W in lattice:
        scores = {t: dimension(W & blocks[t]) - t.bit_count() // 2
                  for t in masks}
        for t in masks:
            if scores[t] != max(scores.values()):
                continue
            for K in lattice:
                if not K <= W:
                    continue
                kernel = K & blocks[t]
                dual = annihilator(kernel, 4) & blocks[t]
                outside = {x & (15 ^ t) for x in W}
                for s in masks:
                    if s & t == 0:
                        assert dimension(outside & blocks[s]) <= s.bit_count() // 2
                    if s & t == s:
                        r = dimension({x & s for x in kernel})
                        top = dimension({x & s for x in W & blocks[t]})
                        assert dimension(dual & blocks[s]) == s.bit_count() - r
                        assert top >= s.bit_count() // 2
                        assert top - r <= dimension(W) - dimension(K)
                        count += 1
    # Deletion need not give the corresponding intersection bound.
    diagonal = span([5, 10])
    assert dimension(diagonal & blocks[3]) == 0
    assert dimension({x & 3 for x in diagonal}) == 2
    return count


def rounding():
    # Worst coefficients after moving the bare logical term left.
    alpha = Fraction(1, 1024)
    beta = 3 * alpha
    left = 1 - beta - (1 + beta) * alpha
    assert 3 / left <= 4 and 2 * beta / left <= Fraction(1, 64)
    assert (Fraction(15, 16) / 64 -
            Fraction(1, 16) * Fraction(3, 4)) == -Fraction(33, 1024)


def hidden_clicks():
    # At each word the two independent hidden branches force local
    # clicks. Allow arbitrary, even correlated, background clicks.
    choices = tuple(Fraction(i, 4) for i in range(5))
    count = 0
    for p, q, a, b, both in product(choices, repeat=5):
        if not max(0, a + b - 1) <= both <= min(a, b):
            continue
        click_y = q + (1 - q) * b
        joint = p * q + p * (1 - q) * b + (1 - p) * q * a
        joint += (1 - p) * (1 - q) * both
        assert joint >= p * click_y >= p * q
        count += 1
    return count


if __name__ == "__main__":
    cycle()
    rounding()
    print("Cycle and rounding passed,", quotient_tests(),
          "cut tests,", hidden_clicks(), "hidden branch tests")
