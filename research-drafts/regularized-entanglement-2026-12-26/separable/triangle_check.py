"""Exact small examples for the triangle argument. No random real arithmetic."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

P = 7
F = range(P)
RNG = Random(703414)


def rank(rows):
    basis = {}
    for row in rows:
        r = [x % P for x in row]
        for i, piv in basis.items():
            r = [(v-r[i]*w) % P for v, w in zip(r, piv)]
        if any(r):
            i = next(i for i, x in enumerate(r) if x)
            inv = pow(r[i], -1, P)
            basis[i] = [(x*inv) % P for x in r]
    return len(basis)


def square():
    good = []
    count = 0
    for s, t, b, c, u, v in product((1, 2), (1, 2), range(1, P), range(1, P), F, F):
        def eq(x, y):
            return ((b*x**s+u)**2-c*y**t-v) % P == 0
        a = sum(eq(x, x) for x in F)
        if a == P:
            good.append((s, t, b, c, u, v))
        else:
            assert a <= 4
        assert sum(eq(x, y) for x in F for y in F) <= 4*P
        count += 2
    assert good == [(1, 2, b, b*b % P, 0, 0) for b in range(1, P)]
    for a, b, c in product(good, repeat=3):
        assert any(a[j]*b[j]*c[j] % P != P-1 for j in (2, 3))
    print("Polynomial restrictions", count, "identities", len(good))


def mask_counts():
    count = 0
    for pattern in product(range(3), repeat=6):
        # 0, 1, 2 encode zero, partial, full.
        plus, minus = pattern[:3], pattern[3:]
        if any(x[i] == x[j] == 2 and y[3-i-j] for x, y in
               ((plus, minus), (minus, plus)) for i, j in combinations(range(3), 2)):
            continue
        count += 1
        score = sum(x[i] == x[j] == 2 for x in (plus, minus)
                    for i, j in combinations(range(3), 2))
        assert score <= 3
        assert (score == 3) == (sorted((plus, minus)) == [(0, 0, 0), (2, 2, 2)])
    print("Admissible two-order patterns", count)


def mixed_rank():
    # The first two families start at their pivots. The third ends there.
    # Check the conditional rank bound with and without a lower-order matrix.
    checks = 0
    for m in range(1, 5):
        for _ in range(3):
            A = [[(RNG.randrange(P) if j > i else int(i == j)) for j in range(m)]
                 for i in range(m)]
            B = [[(RNG.randrange(P) if j > i else int(i == j)) for j in range(m)]
                 for i in range(m)]
            C = [[(RNG.randrange(P) if j < i else int(i == j)) for j in range(m)]
                 for i in range(m)]
            start = [[RNG.randrange(P) for _ in range(m)] for _ in range(m)]
            dist = Counter()
            for w in product(F, repeat=m):
                v = [sum(a*b for a, b in zip(w, col)) % P for col in zip(*C)]
                H = [[start[i][j]+sum(a*b*c for a, b, c in zip(A[i], B[j], v))
                      for j in range(m)] for i in range(m)]
                dist[rank(H)] += 1
                checks += 1
            assert sum(Q(cnt, P**(m+r)) for r, cnt in dist.items()) <= (1-Q(36, 49))**m
    print("Triangular contractions", checks)


def sub(A, I, J):
    return [[A[i][j] for j in J] for i in I]


def inv_matrix(n):
    while True:
        A = [[RNG.randrange(P) for _ in range(n)] for _ in range(n)]
        if rank(A) == n:
            return A


def common_minors(A, B):
    n = len(A)
    for t in range(n//2, -1, -1):
        for J in combinations(range(n), t):
            for R in combinations(range(n), t):
                if rank(sub(A, R, J)) < t:
                    continue
                for S in combinations([i for i in range(n) if i not in R], t):
                    if rank(sub(B, S, J)) == t:
                        return t, R, S, J
    raise AssertionError


def residuals():
    counts = Counter()
    for n in range(1, 9):
        for j in range(10):
            A, B = inv_matrix(n), inv_matrix(n)
            if j < 5:
                A = [[int(i == k) for k in range(n)] for i in range(n)]
                B = [[(a+int(k == 0)*int(i <= j)*RNG.randrange(P)) % P
                      for k, a in enumerate(row)] for i, row in enumerate(A)]
                B[0][0] = 1
            t, R, S, J = common_minors(A, B)
            counts[t] += 1
            same = []
            for h in range(n):
                if h in J:
                    continue
                modes = []
                for M, rows in ((A, R), (B, S)):
                    modes.append([i for i in range(n) if i not in R+S and
                                  rank(sub(M, rows+(i,), J+(h,))) == t+1])
                assert all(a == b for a in modes[0] for b in modes[1])
                if modes[0] and modes[1]:
                    assert modes[0] == modes[1] and len(modes[0]) == 1
                    same.append(modes[0][0])
            assert len(same) >= n-7*t
            assert len(set(same)) >= n-10*t
    print("Disjoint minors by size", sorted(counts.items()))


def rank_formula():
    # Contract x in (x,xF), compare the actual trilinear restriction with
    # the diagonal-plus-product expression, and count its two null spaces.
    checks = 0
    for m in range(1, 4):
        for _ in range(4):
            A, B, C = [inv_matrix(m) for __ in range(3)]
            for x in product(F, repeat=m):
                y = tuple(sum(a*b for a, b in zip(x, col)) % P for col in zip(*A))
                H = [[(int(i == j)*x[i] + sum(a*b*c for a, b, c in zip(B[i], y, C[j])))
                      % P for j in range(m)] for i in range(m)]
                for i, j in product(range(m), repeat=2):
                    v = [int(k == i) for k in range(m)] + B[i]
                    w = [int(k == j) for k in range(m)] + C[j]
                    assert H[i][j] == sum(a*b*c for a, b, c in zip(x+y, v, w)) % P
                if m <= 2:
                    for matrix in (H, list(zip(*H))):
                        ker = sum(all(sum(a*b for a, b in zip(z, row)) % P == 0
                                      for row in matrix) for z in product(F, repeat=m))
                        assert ker == P**(m-rank(H))
                checks += 1
    print("Graph contractions", checks)


def flatten():
    # Verify all three pairwise flattenings have disjoint columns.
    raw = [((x, y), (y, z), (z, x), (x*y*z+(x*y*z)**2) % P)
           for x, y, z in product(F, repeat=3)]
    for i in range(3):
        assert len(set((row[(i+1) % 3], row[(i+2) % 3]) for row in raw)) == P**3
        assert Counter(row[i] for row in raw) == Counter({e: P for e in product(F, repeat=2)})
    # Nonuniform laws on a small group, actual iterated differences.
    m = Counter({x: x+1 for x in F})
    prev = Q(1)
    for _ in range(6):
        v = Q(sum(z*z for z in m.values()), m.total()**2)
        assert v <= prev
        nxt = Counter()
        for i, j in product(F, repeat=2):
            nxt[(i-j) % P] += m[i]*m[j]
        assert Q(max(nxt.values()), nxt.total()) == v
        prev, m = v, nxt
    print("Triangle support and six convolution steps verified")


if __name__ == "__main__":
    square()
    mask_counts()
    mixed_rank()
    residuals()
    rank_formula()
    flatten()
