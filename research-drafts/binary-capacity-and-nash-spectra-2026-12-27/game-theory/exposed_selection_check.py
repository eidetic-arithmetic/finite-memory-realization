"""Finite check of the pentagon test in exposed-selection.tex, Theorem 7.3.

Run with python3 exposed_selection_check.py. No external dependencies.
A set is a bit mask, with tensor bits first. Use inclusion order throughout.
Enumerate all posets on four split labels compatible with their given linear
extensions, and all union-closed, surjective families containing every reset.
Counts are for these presentations, without quotienting by isomorphism.
They are abstract order tests and make no assertion of game realizability.
Each output gives the two carrier sizes, family count, and failure count.
"""

if not __debug__:
    raise RuntimeError("Run without optimization to enable assertions")

from itertools import product, combinations

def posets(n):
    # P[i] is the principal upper set of i.
    edges = list(combinations(range(n), 2))
    for pattern in product(range(2), repeat=len(edges)):
        P = [1 << i for i in range(n)]
        for yes, (i, j) in zip(pattern, edges):
            if yes:
                P[i] |= 1 << j
        if all((not u >> j & 1 or v & u == v for u in P for j, v in enumerate(P))):
            yield P

def ups(P):
    return [u for u in range(1 << len(P)) if all((not u >> i & 1 or u & v == v for i, v in enumerate(P)))]

def check(P, Q):
    n = len(P)
    A = ups(P)
    B = [b << n for b in ups(Q)]
    optional = [a | b for a in A if a for b in B]
    assert len(optional) <= 16
    for m in range(1 << len(optional)):
        S = set(B) | {w for i, w in enumerate(optional) if m >> i & 1}
        if len({s % (1 << n) for s in S}) < len(A) or not all((x | y in S for x in S for y in S)):
            continue
        # Internal meet is the largest attainable subset of the intersection.
        meet = {}
        for x in S:
            for y in S:
                t = 0
                for s in S:
                    if s & (x & y) == s:
                        t |= s
                meet[x, y] = t
        mod = all((meet[x | z, y] == meet[x, y] | z for x in S for z in S for y in S if z & y == z))
        closed = all((x & y in S for x in S for y in S))
        assert mod == closed
        # Test the principal pairs and reconstruct all five pentagon elements.
        missing = False
        for i, p in enumerate(P):
            F = max(B)
            for x in S:
                if x >> i & 1:
                    F &= x
            if p | F in S:
                continue
            missing = True
            Y = next((x for x in S if x % (1 << n) == p))
            for X in S:
                if not X >> i & 1:
                    continue
                b = meet[X, Y]
                if b >> i & 1:
                    Y = b
                    continue
                z = Y // (1 << n) << n
                d = b | z
                assert len({b, d, Y, X, X | z}) == 5 and meet[X, d] == b and (X | d == X | Y == X | z)
                break
            else:
                assert False
        assert missing != mod
        yield int(missing)


for (n, k), expected in [((1, 3), (62, 22)), ((2, 2), (148, 108)), ((3, 1), (166, 126))]:
    out = [r for P in posets(n) for Q in posets(k) for r in check(P, Q)]
    assert (len(out), sum(out)) == expected
    print(n, k, len(out), sum(out))
