"""Enumerate actual output-confusability graphs for small first codebooks.

Only standard-library Python is required. The calculation does not use a
projection-dimension bound. Visible dummy letters separate the second
codebook into independently optimizable pieces.
"""

from functools import lru_cache
from itertools import combinations, product
from math import comb


def powerset(items):
    items = tuple(items)
    for length in range(len(items) + 1):
        yield from combinations(items, length)


def independent(observations):
    # Entries of observations are sets of actual possible output words.
    n = len(observations)
    masks = [
        sum(1 << j for j, y in enumerate(observations) if i != j and not x.isdisjoint(y))
        for i, x in enumerate(observations)
    ]

    @lru_cache(None)
    def search(remaining):
        if not remaining:
            return 0
        pivot = max(
            (i for i in range(n) if (remaining >> i) & 1),
            key=lambda i: (masks[i] & remaining).bit_count(),
        )
        if not remaining & masks[pivot]:
            return remaining.bit_count()
        others = remaining ^ (1 << pivot)
        return max(search(others), 1 + search(others & ~masks[pivot]))

    return search((1 << n) - 1)


def test(partitions, n, known=None):
    q, r = len(partitions), len(partitions[0])
    L = r * (q - 1)

    @lru_cache(None)
    def second_count(projected):
        # Only active positions remain. Every projected state is possible.
        length = len(next(iter(projected)))
        sets = []
        for word in product(range(r), repeat=length):
            sets.append(
                {
                    tuple((x, partitions[x][v]) for x, v in zip(state, word))
                    for state in projected
                }
            )
        return independent(sets)

    alpha = tuple(second_count(frozenset(product(range(q), repeat=s))) for s in range(n + 1))
    if known is not None:
        assert alpha == known, alpha
    expected = q**n * sum(comb(n, s) * L ** (n - s) * a for s, a in enumerate(alpha))
    first_words = tuple(product(range(q), repeat=n))
    best = 0
    for A in powerset(first_words):
        if not A:
            continue
        count = 0
        for S in powerset(range(n)):
            projected = frozenset(tuple(x[i] for i in S) for x in A)
            count += L ** (n - len(S)) * second_count(projected)
        best = max(best, len(A) * count)
        assert len(A) * count <= expected, (A, count, expected)
    assert best == expected
    return 2 ** len(first_words) - 1


if __name__ == "__main__":
    cases, books = 0, 0
    # All pairs of partitions of a three-element set
    three = ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2))
    for parts in product(three, repeat=2):
        books += test(parts, 3)
        cases += 1
    # Every triple of partitions of the same set
    for parts in product(three, repeat=3):
        books += test(parts, 2)
        cases += 1
    # Five-cycle edge-color classes. Also tests alpha_2 > alpha_1^2.
    c5 = ((0, 0, 1, 1, 2), (0, 1, 1, 2, 2), (0, 1, 2, 3, 0))
    books += test(c5, 2, (1, 2, 5))
    cases += 1
    print(f"Checked {cases} tables and {books} nonempty first codebooks")
