"""Exact finite checks for the rank arguments in Appendices C and D."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random

from verify_sharp import acting, alternating, dot, kernel, rank

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def vectors(rows):
    cons = [0]
    for row in rows:
        cons += [v ^ row for v in cons]
    return cons


def subspaces(n):
    # Canonical reduced echelon bases, including both extremes.
    for k in range(n+1):
        for pivots in combinations(range(n), k):
            free = [(r, j) for r, i in enumerate(pivots) for j in range(i)
                    if j not in pivots]
            for mask in range(2**len(free)):
                rows = [1 << p for p in pivots]
                for z, (r, j) in enumerate(free):
                    rows[r] ^= ((mask >> z) & 1) << j
                yield tuple(rows)


def trace_space(rows, keep):
    """Intersect with the subspace on the kept coordinates."""
    rows = tuple(rows)
    inactive = sum(1 << j for j in range(max((v.bit_length() for v in rows), default=0))
                   if not keep >> j & 1)
    eqs = [sum(((x >> i) & 1) << j for j, x in enumerate(rows))
           for i in range(inactive.bit_length()) if inactive >> i & 1]
    return tuple(xorrows(rows, k) for k in kernel(eqs, len(rows)))


def xorrows(rows, vector):
    x = 0
    for i, r in enumerate(rows):
        if vector >> i & 1:
            x ^= r
    return x


def dim(rows, S):
    return len(rows)-rank([v & ~S for v in rows])


def binary_mask(mask, s):
    return sum(((1 << s)-1) << (i*s) for i in range(mask.bit_length()) if mask >> i & 1)


def graph_rows(a, b, c):
    s = len(a)
    return tuple([x ^ (c[i] << s) for i, x in enumerate(a)] +
                 [(x << s) ^ sum(((u >> j) & 1) << i for i, u in enumerate(c))
                  for j, x in enumerate(b)])


def completion():
    # Vary both diagonal ranks. In dimension four all alternating
    # matrices of a given rank are congruent, so one representative works.
    for s in [2, 4]:
        diag = {rank(a): tuple(a) for a in alternating(s)}
        assert set(diag) == set(range(0, s+1, 2))
        total = 2**(s*s)
        pairs = list(combinations_with_replacement(diag.items(), 2))
        for (ra, a), (rb, b) in pairs:
            law = Counter(2*s-rank(graph_rows(a, b, c)) for c in product(range(2**s), repeat=s))
            assert all(not (d & 1) for d in law)
            assert 6*law[0] >= total
            q = 2**s
            assert sum((1 << d)*n for d, n in law.items())*q*q == total*(
                q*q + ((q >> ra)+(q >> rb)-2)*q + 2*(q-1)**2)
        print(f"Uniform crosses of width {s}, all {len(pairs)} diagonal rank pairs passed.")


def basis_space(rows, sizes, cap):
    # Exhibit the independent representatives directly by testing coordinate
    # subsets, with at most cap tested coordinates per block.
    for cols in combinations(range(sum(sizes)), len(rows)):
        histogram = Counter(next(j for j in range(len(sizes)) if c < sum(sizes[:j+1]))
                            for c in cols)
        if max(histogram.values(), default=0) > cap:
            continue
        if rank([v & sum(1 << i for i in cols) for v in rows]) == len(rows):
            return True
    return False


def rank_cut():
    # Exhaustive verification of the cut bound on all subspaces over
    # three width-two blocks, with a non-uniformly oriented field graph.
    M, s = 3, 2
    masks = [binary_mask(t, s) for t in range(1 << M)]
    H = [tuple((2 | (h >> i & 1)) << (s*i) for i in range(M)) for h in range(2**M)]
    total = Counter()
    for W in subspaces(s*M):
        dims = [dim(W, t) for t in masks]
        score = [d - i.bit_count() for i, d in enumerate(dims)]
        exact = sum(len(W)+len(L)-rank(W+L) for L in H)
        for T, m in enumerate(masks):
            if score[T] != max(score):
                continue
            keep = trace_space(W, m)
            size = T.bit_count()
            C = size*s-len(keep)
            outside = [r for r in W if r & ~m]
            # Keep a linearly independent list of projected rows.
            R = []
            for v in outside:
                if rank(R+[v & ~m]) > len(R):
                    R.append(v & ~m)
            inside = kernel(list(keep)+[1 << j for j in range(s*M) if not m >> j & 1], s*M)
            assert len(inside) == C and len(R) == len(W)-len(keep)
            for U in (R, inside):
                assert all(dim(U, a) <= j.bit_count() for j, a in enumerate(masks))
                assert basis_space(U, [s]*M, 1)
            # 2^E[dim] <= 2^(size-C) (3/2)^(C+dim R).
            assert F(2)**exact <= (F(2)**(size-C)*F(3, 2)**(C+len(R)))**len(H)
            total[len(W)] += 1
    print(f"All 2825 test spaces, {sum(total.values())} optimal cuts and both quotas passed.")
    assert sum(1 for _ in subspaces(M*s)) == 2825


def logical():
    # Two qubits, X=1, Z=2, Y=3, low two bits are the first qubit.
    J = [2, 1, 8, 4]
    spaces = list(subspaces(4))
    assert len(spaces) == 67

    def perpendicular(basis):
        return kernel([acting(J, x) for x in basis], 4)

    def intersection(X, Y):
        return len(X)+len(Y)-rank(X+Y)

    stabs = [L for L in spaces if len(L) == 2 and rank(list(L)+perpendicular(L)) == 2]
    assert len(stabs) == 15
    for g in range(1, 16):
        logical_axes = [L for L in stabs if g in vectors(L)]
        assert len(logical_axes) == 3
        for W in spaces:
            k = int(g in vectors(W))
            j = intersection(W, tuple(perpendicular((g,))))-k
            excess = sorted(intersection(W, L)-k for L in logical_axes)
            assert excess == [[0, 0, 0], [0, 0, 1], [1, 1, 1]][j]

    axes = (1, 3, 2)
    triples = [tuple(a | (axes[(i+g) % 3] << 2) for i, a in enumerate(axes))
               for g in range(3)]
    assert len(set(sum(triples, ()))) == 9
    for T in triples:
        assert T[0] ^ T[1] == T[2]
        assert any(set(vectors(L)) == {0, *T} for L in stabs)
    scores = Counter(sum(intersection(W, L)
                         for W in [(1, 2)]*2+[T[:2] for T in triples]) for L in stabs)
    assert scores == {3: 12, 2: 3}
    # The product of pure states with all three Bloch entries 1/sqrt(3).
    # Every tested two-body expectation is exactly 1/3. The eigenvalue
    # patterns multiply to -1, so the outcome laws can be checked in Q.
    probs = sorted((1+F(sum(z), 3))/4 for z in product([-1, 1], repeat=3)
                   if prod(z) == -1)
    assert probs == [0, F(1, 3), F(1, 3), F(1, 3)]
    assert 2**5 > 3**3
    print("Logical restrictions passed for 15 codes and 67 subspaces each."
          " Two-qubit strict advantage confirmed.")


if __name__ == '__main__':
    completion()
    rank_cut()
    logical()
