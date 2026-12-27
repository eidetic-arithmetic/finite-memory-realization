"""Test the cyclic symmetrization independently by exhaustive enumeration."""

from collections import Counter, defaultdict
from itertools import product
from math import gcd


def test(m, u, mm, uu):
    assert 2 * u * uu >= m * mm
    z = 2 * u * (uu // gcd(uu, 2 * m))
    old = [
        tuple(a + (b * u + x) % (2 * u) for x in range(m))
        for a in range(0, z, 2 * u)
        for b in (0, 1)
    ]
    negative_points = {f[x] for f in old for x in range(u, m)}
    holes = sorted(set(range(z)) - negative_points)
    good = [(f, c) for f in old for c in range(m)]
    g = len(good)
    assert g % uu == 0
    h = g // uu * (mm - uu)
    bad = [((point,) * m, 0) for point in holes[:h]]
    assert len(bad) == h
    occurs = defaultdict(lambda: ([], []))
    y = 0
    for d in range(m):
        for t in product(range(z), repeat=m):
            for sign, data in enumerate((good, bad)):
                for f, c in data:
                    label = tuple(
                        ((f[x] + t[(x + c) % m]) % z, (x + c + d) % m) for x in range(m)
                    )
                    occurs[label][sign].append(y)
            y += 1
    assert len(occurs) == y == m * z**m
    counts = Counter()
    for f, (p, n) in occurs.items():
        assert len(p) == g and len(n) == h and len(set(p + n)) == g + h
        for i in range(g // uu):
            e = p[uu * i : uu * (i + 1)] + n[(mm - uu) * i : (mm - uu) * (i + 1)]
            for x, X in enumerate(f):
                for r, R in enumerate(e):
                    counts[X, R, x < u and r < uu] += 1
    assert max(counts.values()) == 1
    assert sum(s for X, R, s in counts) == z * m * y
    assert (len(counts) == 2 * z * m * y) == (2 * u * uu == m * mm)
    print((m, u, mm, uu), (z * m, y), len(counts))


for args in [(3, 2, 4, 3), (3, 2, 5, 4), (4, 3, 3, 2), (4, 3, 5, 4)]:
    test(*args)
