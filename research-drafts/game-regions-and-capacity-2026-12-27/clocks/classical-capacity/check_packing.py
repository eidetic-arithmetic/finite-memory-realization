"""Exhaustive small checks for the signed box lemma and billing rule."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import prod


def contents(z, m, u, boxes):
    """Check every input of every injection and return its signed coverage."""
    coverage = Counter()
    for axes in boxes:
        for n, r, f in zip(z, m, axes):
            assert len(f) == len(set(f)) == r
            assert all(0 <= x < n for x in f)
        for src in product(*map(range, m)):
            pt = tuple(f[x] for f, x in zip(axes, src))
            side = all(x < a for x, a in zip(src, u))
            coverage[pt, side] += 1
    assert max(coverage.values()) == 1
    assert sum(sign for _, sign in coverage) == prod(z)
    assert len(boxes) * prod(m) == len(coverage)
    if 2 * prod(u) == prod(m):
        assert len(coverage) == 2 * prod(z)
    return coverage


def lift(z, m, u, ordinary, negative, mm, uu):
    """Reassemble a balanced slice by the permutation averaging argument."""
    assert len(ordinary) * (mm - uu) == len(negative) * uu
    groups = defaultdict(lambda: ([], []))
    y = 0
    for _ in range(uu):
        for ps in product(*(permutations(range(n)) for n in z)):
            for tag, boxes in enumerate((ordinary, negative)):
                for box in boxes:
                    transformed = tuple(tuple(p[x] for x in f) for p, f in zip(ps, box))
                    groups[transformed][tag].append(y)
            y += 1
    lifted = []
    for fs, (good, bad) in groups.items():
        assert len(set(good + bad)) == len(good + bad)
        packets, remainder = divmod(len(good), uu)
        assert remainder == 0
        assert len(bad) == packets * (mm - uu)
        for i in range(packets):
            next_axis = tuple(
                good[i * uu : (i + 1) * uu] + bad[i * (mm - uu) : (i + 1) * (mm - uu)]
            )
            lifted.append(fs + (next_axis,))
    return contents(z + (y,), m + (mm,), u + (uu,), lifted)


def check_lift():
    # A one-dimensional slice already divisible without vertex enlargement.
    # It has three ordinary boxes, each giving two + signs and one - sign.
    ordinary = [((2 * i, 2 * i + 1, (2 * i + 2) % 6),) for i in range(3)]
    contents((6,), (3,), (2,), ordinary)
    negative = [((1, 3, 5),)]
    c = lift((6,), (3,), (2,), ordinary, negative, 4, 3)
    assert len(c) == 2 * 6 * 3 * 720
    return len(c)


def check_small_construction():
    # A six-box example with all output sizes six, bypassing permutation
    # averaging. Name the six axis values by the directed edges of a triangle.
    edges = list(permutations(range(3), 2))
    boxes = []
    for e, (i, j) in enumerate(edges):
        row = [q for q, (a, _) in enumerate(edges) if a == i]
        col = [q for q, (a, _) in enumerate(edges) if a != j and q != e]
        boxes.append((tuple(row + [edges.index((j, i))]), tuple(col + [e])))
    return len(contents((6, 6), (3, 4), (2, 3), boxes))


def check_arithmetic():
    # Parameter-independent arithmetic of slice construction, including
    # nonsaturated prefixes in dimensions higher than one.
    count = 0
    for k in range(1, 5):
        for sizes in product(range(2, 10), repeat=k):
            M, U = prod(sizes), prod(x - 1 for x in sizes)
            for m in range(2, 20):
                for u in range(1, m):
                    if 2 * U * u < M * m:
                        continue
                    g, h = M * u, M * (m - u)
                    assert h * u == g * (m - u)
                    assert 0 < h <= (2 * U - M) * u
                    assert (2 * U - M) * u - h == 2 * U * u - M * m
                    count += 1
    return count


def check_payments():
    count = 0
    # A fixed word of activations, arbitrary public word, integer 2^B.
    for w0 in range(2, 8):
        for w1 in range(1, 2 * w0):
            z = 2 * w0 * w1
            ell = z // w0
            encoded = set()
            for index in range(ell):
                err = set()
                for bit, w in product(range(2), range(w0)):
                    out = ((index + bit) % ell, w)
                    assert (out[0] - bit) % ell == index
                    err.add(out)
                    encoded.add((bit, out))
                    count += 1
                assert len(err) == 2 * w0
            assert len(encoded) == 2 * z
            for mask in product((0, 1), repeat=5):
                direct = prod((2 * z // w1) if a else ell for a in mask)
                price = Fraction(2 * w0, w1)
                assert direct == ell**5 * price ** sum(mask)
    return count


if __name__ == "__main__":
    print(check_lift(), "signed points after permutation averaging")
    print(check_small_construction(), "signed points in a six-box example")
    print(check_arithmetic(), "slice counts")
    print(check_payments(), "dummy and payment encodings")
