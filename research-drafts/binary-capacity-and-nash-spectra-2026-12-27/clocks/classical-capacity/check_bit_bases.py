"""Exact balancing, separation and decoding of the binary first alphabet."""
from itertools import permutations, product

PORTS = (-2, -1, 1, 2)
SIGNS = (-1, 1)


def masks(role, j, x, y):
    k = 1 if j > 0 else -1
    flags = [role != "D"] * 8
    for port in PORTS:
        flags.extend([role == "R" or (role == "D" and port == j)] * 7)
    for sign in SIGNS:
        flags.extend([role == "L" or (role == "D" and sign == k)] * 38)
    for h, sign in product((1, 2), SIGNS):
        flags.extend([(role == "R" and j == h) or (role == "D" and sign == k)] * 24)
    for port, e in product(PORTS, range(2)):
        flags.append(role == "R" or (role == "L" and x == e) or
                     (role == "D" and port == j and x != e))
    for sign, e in product(SIGNS, range(2)):
        flags.extend([role == "L" or (role == "R" and y == e) or
                      (role == "D" and sign == k and y != e)] * 2)
    return tuple(flags)


def all_flags():
    for x in range(2):
        yield "L", 0, x, None
    for j, y in product((1, 2), range(2)):
        yield "R", j, None, y
    for j, x, y in product(PORTS, range(2), range(2)):
        if j < 0 or x == y:
            yield "D", j, x, y


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            k = v.bit_length()
            if k in pivots:
                v ^= pivots[k]
            else:
                pivots[k] = v
                break
    return len(pivots)


def action(gens, mark, patterns):
    n = len(mark)
    flags = [("L", 0, x, None) for x in mark]
    # Each physical bit is a row on the 3n free coordinates.
    bits = [1 << i for i in range(n)]
    for j, perm in enumerate(gens, 1):
        for v, w in enumerate(perm):
            r = 1 << (j*n + v)
            flags.extend([("R", j, None, mark[v]), ("D", j, mark[v], mark[v]),
                          ("D", -j, mark[w], mark[v])])
            bits.extend([r, r ^ (1 << v), r ^ (1 << w)])
    assert len(flags) == 7*n
    total = 0
    for mask in set(zip(*(patterns[f] for f in flags), strict=True)):
        assert sum(mask) == 3*n
        assert rank(x for x, keep in zip(bits, mask, strict=True) if keep) == 3*n
        total += 1
    return total


def main():
    flags = list(all_flags())
    patterns = {flag: masks(*flag) for flag in flags}
    assert len(flags) == len(patterns) == len(set(patterns.values())) == 18
    for pattern in patterns.values():
        assert len(pattern) == 224 and sum(pattern) == 96
    for x, y in permutations(patterns.values(), 2):
        assert any(a and not b for a, b in zip(x, y, strict=True))
    actions = bases = 0
    for n in range(1, 5):
        for pair in product(permutations(range(n)), repeat=2):
            for mark in product(range(2), repeat=n):
                bases += action(pair, mark, patterns)
                actions += 1
    print("Distinct flags, marked actions, full-rank decoding sets", len(flags), actions, bases)


if __name__ == "__main__":
    main()
