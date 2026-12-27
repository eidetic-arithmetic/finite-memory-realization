"""Finite checks of the exact two-permutation encoding in boolean.tex."""

from itertools import permutations, product
from random import Random


def inverse(p):
    q = [None] * len(p)
    for v, w in enumerate(p):
        q[w] = v
    assert all(w is not None for w in q)
    return q


def shift(p, k, v):
    for _ in range(k):
        v = p[v]
    return v


def decode(r, a, m, d, q):
    """Read the bases, partial generators, and q low-endian colour bits."""
    inv = inverse(r)
    base = [v for v in range(len(a)) if a[v] == v and
            all(a[x] != x for x in [shift(r, k, v) for k in range(1, m)])]
    assert len({shift(r, k, v) for k in range(m) for v in base}) == m * len(base)

    def read(j, v):
        x = shift(r, 2 * j + 1, v)
        return shift(inv, 2 * j + 1, a[a[x]])

    edges = [{v: read(j, v) for v in base if read(j, v) in base} for j in range(d)]
    for edge in edges:
        assert len(set(edge.values())) == len(edge)
        missing = sorted(set(base) - set(edge))
        holes = sorted(set(base) - set(edge.values()))
        completed = dict(edge)
        completed.update(zip(missing, holes))
        assert set(completed.values()) == set(base)
        assert {w: v for v, w in completed.items() if v in edge} == {w: v for v, w in edge.items()}
    colours = {v: sum((read(d + j, v) != v) << j for j in range(q)) for v in base}
    return base, edges, colours


def encode(data, colours, q, m):
    n, d = len(colours), len(data)
    assert m >= 1 + 2 * (d + q)

    def vertex(copy, v, k):
        return (copy * n + v) * m + k

    r, a = [], []
    for copy, v, k in product(range(2), range(n), range(m)):
        r.append(vertex(copy, v, (k + 1) % m))
        j = (k - 1) // 2
        if k == 0:
            a.append(vertex(copy, v, k))
        elif j >= d + q:
            a.append(vertex(1 - copy, v, k))
        elif k % 2:
            a.append(vertex(copy, v, k + 1))
        elif j < d:
            a.append(vertex(copy, data[j][v], k - 1))
        else:
            bit = (colours[v] >> (j - d)) & 1
            a.append(vertex(copy ^ bit, v, k - 1))
    inverse(a)
    base, edges, labels = decode(r, a, m, d, q)
    assert base == list(range(0, 2 * n * m, m))
    for copy, v in product(range(2), range(n)):
        x = vertex(copy, v, 0)
        assert labels[x] == colours[v]
        assert all(edge[x] == vertex(copy, p[v], 0) for edge, p in zip(edges, data))
    # Test simultaneous realization of a denominator-m table varying with colour.
    reward = {x: (labels[x] + 3 * (x == edges[0][x])) % (m + 1) for x in base}
    accepted = {shift(r, k, x) for x in base for k in range(reward[x])}
    assert len(accepted) == 2 * sum((colours[v] + 3 * (v == data[0][v])) % (m + 1)
                                    for v in range(n))


def check():
    trials = 0
    for n in range(1, 6):
        for r, a in product(permutations(range(n)), repeat=2):
            decode(r, a, 3, 1, 0)
            decode(r, a, 5, 1, 1)
            trials += 2
    rng = Random(8675309)
    examples = 0
    for n, q, d, spare in product(range(1, 9), range(4), range(1, 5), range(4)):
        data = [rng.sample(range(n), n) for _ in range(d)]
        colours = [rng.randrange(1 << q) for _ in range(n)]
        encode(data, colours, q, 1 + 2 * (d + q) + spare)
        examples += 1
    print(f"Checked {trials} arbitrary pairs and {examples} coloured actions")


if __name__ == "__main__":
    check()
