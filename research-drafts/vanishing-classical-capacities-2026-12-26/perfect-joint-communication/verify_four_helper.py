"""Exact certificate for a four-input self-complementary helper.

The positive witness uses integer matrices over the reals.
The rank-one tests for the annihilator are only in characteristic 11.
"""
from itertools import combinations, combinations_with_replacement, permutations, product

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")

N = 10**8
V = ((1, 0, 0, -2), (0, 1, -1, 1), (1, 1, 0, 1), (1, -1, 0, 2))
RES = ((0, 1, 1, 0, 0, 1, 0, 0, 0, 0),
       (0, 7, 1, 1, 0, 0, 1, 0, 0, 0),
       (0, 0, 8, 6, 0, 0, 0, 1, 0, 0),
       (5, 3, 9, 7, 2, 0, 0, 0, 0, 1))
B = ((102, -28, -31, 2),
     (-28, 277, -25, -16),
     (-31, -25, 167, 0),
     (2, -16, 0, 43))
C = ((307, -79, 80, -34, -83),
     (-79, 706, -30, 214, -35),
     (80, -30, 395, -63, -219),
     (-34, 214, -63, 420, -141),
     (-83, -35, -219, -141, 1134))
I = range(4)
D = list(product(I, repeat=2))


def transpose(A):
    return [list(v) for v in zip(*A)]


def mm(A, B):
    return [[sum(a*b for a, b in zip(row, col)) for col in zip(*B)] for row in A]


def diag(n, c=1):
    return [[c*int(i == j) for j in range(n)] for i in range(n)]


def leading(A):
    """Fraction-free elimination. Each pivot is a leading determinant."""
    M = [list(row) for row in A]
    assert M == transpose(A)
    d = 1
    while M:
        p = M[0][0]
        assert p > 0
        H = [[p*a-row[0]*b for a, b in zip(row[1:], M[0][1:])] for row in M[1:]]
        assert all(a % d == 0 for row in H for a in row)
        M = [[a//d for a in row] for row in H]
        d = p
    return d


def det4(A):
    def term(p):
        a = 1
        for i in I:
            a *= A[i][p[i]]
        return (-1)**sum(p[i] > p[j] for i, j in combinations(I, 2))*a
    return sum(term(p) for p in permutations(I))


def grams():
    out = []
    for v, row in zip(V, RES):
        a = [[v[i]*v[j]+int(i == j >= 2) for j in I] for i in I]
        k = 0 if v[0] else 1
        idx = (k, 2, 3)
        h = [[a[i][j] for j in idx] for i in idx]
        inv = [[1+v[2]**2+v[3]**2, -v[2], -v[3]], [-v[2], 1, 0], [-v[3], 0, 1]]
        assert mm(inv, h) == diag(3) and max(sum(map(abs, r)) for r in inv) <= 7
        assert leading(h) == 1
        for (i, j), r in zip(combinations_with_replacement(I, 2), row):
            n = N*a[i][j]
            a[i][j] = a[j][i] = n + (r-n+5) % 11-5
            assert a[i][j] % 11 == r and abs(a[i][j]-n) <= 5
        out.append(a)
    inv7 = [[3, -1, -3, -2], [0, 0, -7, 0], [2, 4, 5, 1], [2, -3, -2, 1]]
    assert mm(inv7, transpose(V)) == diag(4, 7)
    assert max(sum(map(abs, r)) for r in inv7) <= 14
    # The columns of the pencil are G_i (1+2t,t,0,0)^T.
    intervals = [(-1, 2), (0, 1), (-1, 3), (-1, 1)]
    for i, (p, q) in enumerate(intervals):
        signs = []
        for u in (-1, 1):
            s, d = p*100+u*q, q*100
            x = (d+2*s, s, 0, 0)
            assert sum(map(abs, x)) <= 3*d
            F = [tuple(sum(a*b for a, b in zip(row, x)) for row in g) for g in out]
            signs.append(det4(F))
            assert all(4*abs(sum(a*b for a, b in zip(v, x))) >= d
                       for j, v in enumerate(V) if j != i)
        assert signs[0]*signs[1] < 0
    return out


def ppt(G):
    K = [[[N*(int((a, b) == (i, j))-int((a, b) == (j, i)))
           for b in I] for a in I] for i, j in list(combinations(I, 2))[1:]]
    assert leading(B) and leading(C)

    def form(A, M):
        X = [[g[i][j] for g in A] for i, j in D]
        return mm(mm(X, M), transpose(X))

    E, F = form(G, B), form(K, C)
    P = [[E[4*i+l][4*k+j]+F[4*i+l][4*k+j] for k, l in D] for i, j in D]
    margin = 10*N**2
    test = [[a-margin*int(i == j) for j, a in enumerate(row)] for i, row in enumerate(P)]
    assert leading(test)
    print("Positive coefficient blocks and 16 positive pivots after subtracting 10 I.")


def curve(t):
    return (7-t, t-6, (t-6)*(t-7), t*(t-6)*(t-7))


def annihilator(G):
    # The symmetric generators are independent by columns 12,13,22,33.
    assert det4([[row[i] for i in (5, 6, 7, 9)] for row in RES]) % 11 != 0
    x = [curve(t) for t in range(8)]
    assert x[6] == (1, 0, 0, 0) and x[7] == (0, 1, 0, 0)
    assert all(det4(A) % 11 for A in combinations(x, 4))
    assert all(a*a % 11 != 7 for a in range(11))
    for g in G:
        def pair(u, v):
            return sum(u[i]*g[i][j]*v[j] for i, j in D)
        assert all(pair(v, v) % 11 == 0 for v in x[:6])
        assert (7*pair(x[6], x[6])-pair(x[7], x[7])) % 11 == 0
        assert pair(x[6], x[7]) == pair(x[7], x[6])
    # On the seventh test the two sides use opposite signs of sqrt(7).
    for z in combinations(x[:6], 3):
        a, b = (det4(z+(v,)) for v in x[6:])
        assert (7*a*a-b*b) % 11
    print("The seven tests and every four-row minor on both sides pass modulo 11.")


if __name__ == "__main__":
    G = grams()
    print("Four disjoint root intervals and all Gram perturbation bounds passed.")
    ppt(G)
    annihilator(G)
