"""Exact rational and split-prime certificates for Appendix G.

No numerical input, linear algebra library or external data is needed.
Rows of the labelled blocks are the transposed code matrices.
"""
from fractions import Fraction
from itertools import product


if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def transpose(M):
    return list(map(list, zip(*M, strict=True)))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mul(A, B):
    B = transpose(B)
    return [[dot(x, y) for y in B] for x in A]


def flatten(M):
    return [a for row in M for a in row]


def chunks(v, width):
    assert len(v) % width == 0
    return [v[i:i+width] for i in range(0, len(v), width)]


def blocks(W):
    return [transpose(A) for A in chunks(transpose(W), 4)]


def compression(S, X, Y):
    return [flatten(mul(mul(x, A), transpose(y)))
            for x, y, A in product(X, Y, S)]


def basis(A, p=0):
    """Echelon form, with pivots normalized. Use Q when p = 0."""
    rows = {}
    for row in A:
        v = [x % p for x in row] if p else list(map(Fraction, row))
        for j in range(len(v)):
            t = v[j]
            if not t:
                continue
            if j not in rows:
                rows[j] = ([(x*pow(t, -1, p)) % p for x in v] if p
                           else [x/t for x in v])
                break
            v = [x-t*y for x, y in zip(v, rows[j], strict=True)]
            if p:
                v = [x % p for x in v]
    return rows


def solve(rows, v, p=0):
    """Back substitution with the free coordinates already assigned."""
    for i in sorted(rows, reverse=True):
        v[i] = -dot(rows[i][i+1:], v[i+1:])
        if p:
            v[i] %= p
    return v


def real_matrices():
    sym = [
        [8, -2, 3, -4, 4, -3, -1, 8, -4, -4],
        [8, -2, 2, 3, -6, 0, -1, 6, -5, -2],
        [2, -6, -3, 0, 2, 5, -3, -6, 1, -6],
        [6, -4, -4, 2, 8, -1, 2, -8, -1, -8],
    ]
    skew = [[-2, 1, 2, 6, -1, 6], [4, -2, 3, -1, 3, -1]]
    S = [[[int(a == b) for b in range(4)] for a in range(4)]]
    for t in sym + skew:
        v = iter(t)
        s = 1 if len(t) == 10 else -1
        A = [[0]*4 for _ in range(4)]
        for a in range(4):
            for b in range(a + int(s < 0), 4):
                A[a][b] = next(v)
                A[b][a] = s*A[a][b]
        assert next(v, None) is None
        S.append(A)

    U = [
        [-17, 44, 3, 61],
        [-59, 69, 21, -68],
        [-39, -51, 127, 20],
    ]
    V = [
        [-14, 14, -7, 8, -12, -63, 13, 16, 17, -10, -44, 39],
        [5, -17, 4, 93, -16, -1, 18, 2, 7, -78, 14, 13],
        [-91, 53, -38, 46, -30, 8, 20, -30, 16, 16, 4, -31],
        [-3, -32, -10, -47, -61, -58, -4, -20, -31, 8, 92, -7],
        [-49, 3, -11, -50, 9, 0, 3, 54, 11, -69, 51, 23],
        [-7, 57, -13, -15, 63, -30, 8, 7, -47, -3, -15, -53],
        [5, -3, 32, 17, 33, 7, 70, -40, -36, -2, 41, 21],
        [30, 31, 28, -4, -50, 15, 56, 60, -14, 4, -1, -39],
    ]
    return S, blocks(U), blocks(V)


def real_certificate():
    S, U, V = real_matrices()
    ranks = []
    for X, Y in product((U, V), repeat=2):
        W = compression(S, X, Y)
        ranks.append(len(basis(W, 101)))
        assert ranks[-1] == len(W) == 7*len(X)*len(Y)
    gaps = []
    for X in (U, V):
        n = len(X[0])
        W = compression(S, X, X)
        b = [10000*int(i == j)*sum(A[a][a] for a in range(4))
             for i, j, A in product(range(len(X)), range(len(X)), S)]
        # Unique minimum Frobenius norm solution W^T (W W^T)^{-1} b.
        G = mul(W, transpose(W))
        e = basis([row+[-a] for row, a in zip(G, b, strict=True)])
        assert set(e) == set(range(len(b)))
        y = solve(e, [0]*len(b)+[1])[:-1]
        v = [dot(row, y) for row in transpose(W)]
        assert [dot(row, v) for row in W] == b
        K = chunks(v, n)
        assert K == transpose(K)
        gap = max(sum(abs(c-int(i == j)) for j, c in enumerate(r))
                  for i, r in enumerate(K))
        assert gap < (Fraction(2, 5) if X is U else Fraction(2, 25))
        gaps.append(-((-1000*gap)//1))
    print("Real ranks", ranks, "row deviations at most", gaps, "per thousand")

def product_coefficients(u, v):
    t = [0]*(len(u)+len(v)-1)
    for i, row in enumerate(u):
        for j, col in enumerate(v):
            t[i+j] += row*col
    return t


def field_certificate():
    p = 13
    assert (5*5+1) % p == 0 and (2*2+1) % 5 == 0
    state = 1

    def array(h, w):
        nonlocal state
        v = []
        for _ in range(h*w):
            state = (48271*state) % 2147483647
            v.append(state % p)
        return chunks(v, w)

    A, B = array(4, 5), array(4, 5)
    equations = transpose([product_coefficients(a, b)
                           for a, b in product(A, B)])
    rows = basis(equations, p)
    assert len(rows) == 9
    S = []
    for j in range(16):
        if j not in rows:
            v = solve(rows, [int(i == j) for i in range(16)], p)
            assert all(dot(r, v) % p == 0 for r in equations)
            S.append(chunks(v, 4))
    assert len(S) == 7
    left, right = {}, {}
    for r, w in [(2, 6), (3, 8), (4, 11)]:
        for side, matrix in [(left, A), (right, B)]:
            side[r] = [transpose([product_coefficients(u, f) for u in matrix])
                       for f in array(r, w-3)]
            assert len(side[r][0]) == w+1

    ranks = {}
    for r, s in product(left, right):
        if r != s and 3 not in (r, s):
            continue
        X, Y = left[r], right[s]
        W = compression(S, X, Y)
        n, m = len(X[0]), len(Y[0])
        for v in W:
            sums = [0]*(n+m-1)
            for i, x in enumerate(v):
                sums[i//m+i % m] += x
            assert all(t % p == 0 for t in sums)
        ranks[r, s] = len(basis(W, p))
        assert ranks[r, s] == len(W) == 7*r*s
    print("Ranks over F_13", ranks)


if __name__ == "__main__":
    real_certificate()
    field_certificate()
