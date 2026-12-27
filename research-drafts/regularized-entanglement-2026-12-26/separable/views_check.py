"""Exact checks for views.tex, using 256-bit truth sets of three-bit tables."""
from itertools import product


FULL = (1 << 256) - 1
BIT = [sum(1 << f for f in range(256) if (f >> x) & 1) for x in range(8)]
FAMILIES = [tuple(e for j, e in enumerate((3, 5, 6)) if (a >> j) & 1) + (7,)
            for a in range(8)] + [()]
SETS = [tuple(i for i in range(4) if (s >> i) & 1) for s in range(1, 16)]


def subsets(mask):
    s = mask
    while s:
        yield s
        s = (s-1) & mask
    yield 0


def coeff(table, x, d):
    ans = 0
    for c in subsets(d):
        ans ^= table[x ^ c]
    return ans


def allowed(table, base, missing, levels, allbits):
    live = sum((v > 0) << j for j, v in enumerate(levels))
    whole = sum((v == 2) << j for j, v in enumerate(levels))
    valid = allbits
    for d in missing:
        if not (d & ~live) and d & whole:
            valid &= ~coeff(table, base, d)
    return valid


def target(words):
    # Truth set of tables whose two-column target is one.
    a, b = (sum(((word >> k) & 1) << j for j, word in enumerate(words))
            for k in (0, 1))
    return BIT[a] ^ BIT[b]


TARGETS = {x: target(x) for x in product(range(4), repeat=3)}


def obstructions(grid):
    """Direct splitting test with entire 2-bit words as single symbols.

    In the expansion around the first element in each set, all coefficients
    on missing supports must vanish. Their union records excluded tables.
    """
    base = tuple(row[0] for row in grid)
    bad = {3: 0, 5: 0, 6: 0, 7: 0}
    for x in product(*grid):
        d = sum((a != b) << j for j, (a, b) in enumerate(zip(base, x)))
        if d in bad:
            v = 0
            for c in subsets(d):
                corner = tuple(x[j] if (c >> j) & 1 else base[j] for j in range(3))
                v ^= TARGETS[corner]
            bad[d] |= v
    return bad


def direct(bad, missing):
    result = FULL
    for d in missing:
        result &= ~bad[d]
    return result


def pivots(row):
    # In dimension two, any two independent differences already span.
    u = {a ^ b for a, b in product(row, repeat=2)}
    plus = [int(any(x & 1 for x in u)), int(2 in u)]
    minus = [int(1 in u), int(any(x & 2 for x in u))]
    assert sum(plus) == sum(minus) and 1 << sum(plus) >= len(row)
    return tuple(a+b for a, b in zip(plus, minus))


def binary_exhaustion():
    patterns = tuple(product(range(3), repeat=3))
    kept = {}
    for w in patterns:
        for m in FAMILIES:
            masks = [allowed(BIT, x, m, w, FULL) for x in range(8)]
            kept[w, m] = 0
            for mask in masks:
                kept[w, m] |= mask
    tested = 0
    for grid in product(SETS, repeat=3):
        bad = obstructions(grid)
        levels = list(zip(*(pivots(a) for a in grid)))
        for m in FAMILIES:
            passing = direct(bad, m)
            assert passing & ~kept[levels[0], m] == 0
            assert passing & ~kept[levels[1], m] == 0
            tested += 256
    print("direct word decompositions tested", tested)
    count = 0
    for x in range(8):
        for w in patterns:
            grid = tuple(((3*((x >> j) & 1),), (0, 3), (0, 1, 2, 3))[z]
                         for j, z in enumerate(w))
            bad = obstructions(grid)
            for m in FAMILIES:
                assert allowed(BIT, x, m, w, FULL) == direct(bad, m)
                count += 256
    print("two-column constructions tested", count)


def incompatible():
    f = [((x & 19) == 19) ^ ((x & 28) == 12) for x in range(32)]
    w = (2, 2, 2, 2, 0)
    missing = [d for d in range(32) if d.bit_count() >= 2]
    for d in (3, 12):
        assert any(allowed(f, x, [d], w, 1) for x in range(32))
    assert not any(allowed(f, x, missing, w, 1) for x in range(32))
    # The same example split across two outputs with a common basepoint.
    f1 = [int((x & 19) == 19) for x in range(32)]
    f2 = [int((x & 28) == 12) for x in range(32)]
    sets = [{x for x in range(32) if allowed(g, x, missing, w, 1)} for g in (f1, f2)]
    assert all(sets) and sets[0].isdisjoint(sets[1])
    print("separate basepoint counts", *map(len, sets), "common", 0)


def hypergraphs():
    edges = [d for d in range(16) if d.bit_count() == 3]
    missing = [d for d in range(16) if d.bit_count() >= 2]
    table = [sum((x & d) == d for d in edges) % 2 for x in range(16)]
    best = 0
    for w in product(range(3), repeat=4):
        ok = any(allowed(table, x, missing, w, 1) for x in range(16))
        vals = [[w[j] for j in range(4) if (d >> j) & 1] for d in edges]
        assert ok == all(min(v) == 0 or max(v) == 1 for v in vals)
        if ok:
            best = max(best, sum(w))
    assert best == 4
    print("complete 3-graph on four vertices, exact total rate", best//2)


if __name__ == "__main__":
    binary_exhaustion()
    incompatible()
    hypergraphs()
