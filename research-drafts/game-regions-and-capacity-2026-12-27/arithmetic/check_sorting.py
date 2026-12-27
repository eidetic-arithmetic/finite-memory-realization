"""Finite exact checks for sorting.tex. No numerical eigensolver needed."""
from fractions import Fraction as F
from itertools import permutations, product


def route(perm):
    """Ascending and descending bit switches routing i to perm[i]."""
    if len(perm) == 2:
        return [(0, {0} if perm[0] else set())]
    n = len(perm)
    inverse = [perm.index(i) for i in range(n)]
    child = {}
    for i in range(n):
        todo = [(i, 0)] if i not in child else []
        while todo:
            j, c = todo.pop()
            if j in child:
                assert child[j] == c
                continue
            child[j] = c
            todo.append((j ^ 1, c ^ 1))
            todo.append((inverse[perm[j] ^ 1], c ^ 1))
    first = {i for i in range(0, n, 2) if child[i]}
    last = {i for i in range(0, n, 2) if child[inverse[i]]}
    halves = []
    for bit in (0, 1):
        half = [perm[i] // 2 for i in range(n) if child[i] == bit]
        halves.append(route(half))
    result = [(0, first)]
    for (r, a), (s, b) in zip(*halves):
        assert r == s
        result.append((r+1, {2*i for i in a} | {2*i+1 for i in b}))
    return result + [(0, last)]


def switches():
    count = 0
    for bits in (1, 2, 3):
        n = 2**bits
        for perm in permutations(range(n)):
            layers = route(perm)
            assert len(layers) == 2*bits-1
            rows = list(range(n))
            for r, active in layers:
                for i in active:
                    assert i & (1 << r) == 0
                    j = i ^ (1 << r)
                    rows[i], rows[j] = rows[j], rows[i]
            assert all(rows[perm[i]] == i for i in range(n))
            count += 1
    return count


def displacements():
    count = 0
    for bits in range(1, 9):
        n = 2**bits
        for d in range(1, n):
            used = set()
            for i in range(n-d):
                j = i
                for r in range(bits):
                    if d & (1 << r):
                        assert (j, r) not in used
                        used.add((j, r))
                        j += 1 << r
                assert j == i+d
                count += 1
    return count


def noncommuting():
    # Each pair of orthogonal directions gives a rank-one resolution.
    bases = [((1, 0), (0, 1)), ((F(3, 5), F(4, 5)), (F(4, 5), F(-3, 5))),
             ((F(5, 13), F(-12, 13)), (F(12, 13), F(5, 13)))]
    labels = [(q, a) for q in range(2) for a in range(2)]
    rows = [dict(zip(names, basis))
            for basis in bases for names in permutations(labels, 2)]
    overlaps = {}
    for i, row in enumerate(rows):
        for j, col in enumerate(rows):
            scale = {}
            for l, (a, b) in row.items():
                for m, (c, d) in col.items():
                    scale[l, m] = F((a*c+b*d)**2, 2)
            assert sum(scale.values()) == 1
            bad = sum(x for ((q, a), (r, b)), x in scale.items()
                      if q > r or (q == r and a != b))
            plus = sum(x for (l, m), x in scale.items() if l > m)
            minus = sum(x for ((q, a), (r, b)), x in scale.items()
                        if (q, -a) > (r, -b))
            assert bad <= plus + minus
            mismatch = sum(x for (l, m), x in scale.items() if l != m)
            bits = sum(x*sum(a != b for a, b in zip(l, m))
                       for (l, m), x in scale.items())
            assert 2*mismatch <= 2*bits
            overlaps[i, j] = plus
    count = 0
    for i, j, k in product(range(len(rows)), repeat=3):
        # Two increments of a dyadic path, height two for four labels.
        assert overlaps[i, k] <= 18*(overlaps[i, j] + overlaps[j, k])
        count += 1
    return count


if __name__ == "__main__":
    print(switches(), "permutations,", displacements(), "dyadic paths,",
          noncommuting(), "ordered triples checked.")
