"""Exact finite checks for Two-Probabilities.md. No numerical tolerance."""

from fractions import Fraction as F
from itertools import product
from random import Random


def scalar_row():
    for t, x, y, k in product([F(0), F(1, 16), F(2, 5)],
                               [-2, 0, F(7, 3)], [F(2, 3), 1], [1, 3]):
        assert -k * (x-t)*(y-t) + k*t*t == -k*x*y + k*t*(x+y)


def clocks():
    intervals = [(F(7, 8 << i), F(9, 8 << i)) for i in range(1, 21)]
    assert all(a > d for (a, _), (_, d) in zip(intervals, intervals[1:]))
    pairs = [(i, total-i) for total in range(1, 12) for i in range(1, total+1)]
    weights = [F(7, 8**(1+v)) for v in range(1, len(pairs)+1)]
    for index in range(1, 12):
        for row in (0, 1):
            for bits in product((0, 1), repeat=3):
                def bit(i, j):
                    if index != i:
                        return 0
                    if not j:
                        return row
                    if j % 2:
                        return row or bits[((j-1)//2) % 3]
                    return row and not bits[((j-2)//2) % 3]
                y = sum(w*bit(*p) for w, p in zip(weights, pairs))
                for w, p in zip(weights, pairs):
                    assert int(y > w/2) == bit(*p)
                    y -= w*bit(*p)
                    assert 0 <= y <= w/7
                assert y == 0


def graphs():
    N, H, R = 16, 32, 3
    n = (N, 2*N, N)
    u = (F(1, 2), -2, 1)
    signs = (1, -1, 0)
    v = (F(1, R), F(-2, R), 0)
    m = ((0, 1, F(-1, 2)), (1, -1, 1), (F(-1, 2), 1, 2))
    M = [F(x*x, H) for x in n]
    links = {}
    for i, j in ((0, 1), (0, 2), (1, 2)):
        count = H*abs(m[i][j])
        assert count % n[i] == count % n[j] == 0
        deg = count // n[i]
        edges = [(q // deg, q % n[j]) for q in range(int(count))]
        assert len(set(edges)) == count
        assert all(sum(x == a for x, _ in edges) == deg for a in range(n[i]))
        assert all(sum(y == a for _, y in edges) == count // n[j]
                   for a in range(n[j]))
        links[i, j] = edges
        links[j, i] = [(b, a) for a, b in edges]
    d = [F(H*u[i], n[i])-signs[i] for i in range(3)]
    for i in range(3):
        assert d[i].denominator == 1 and abs(d[i]) <= N
        assert 2*(M[i]-m[i][i]) > 4*sum(abs(m[i][j]) for j in range(3) if i != j)

    rng = Random(3445)
    cases = 0
    for t in [F(0), F(1, 2), F(1, 32), F(7, 8)]:
        s = F(H, N*R)*t
        assert 0 <= s < 1
        assert all(n[i]*(d[i] + (1+s)*signs[i]) == H*(u[i]+t*v[i])
                   for i in range(3))
        for test in range(108):
            if test < 8:
                A = B = [[(-1)**((test >> i) & 1)]*n[i] for i in range(3)]
            else:
                A, B = [[[rng.choice([-1, 1]) for _ in range(size)] for size in n]
                        for _ in range(2)]
            x, z = [[F(sum(row), len(row)) for row in W] for W in (A, B)]
            score = sum((u[i]+t*v[i])*(x[i]+z[i]) for i in range(3))
            score += sum(m[i][j]*x[i]*z[j] for i, j in product(range(3), repeat=2))
            actual = sum((d[i]+(1+s)*signs[i])*(sum(A[i])+sum(B[i]))
                         + sum(A[i])*sum(B[i]) for i in range(3))
            for (i, j), edges in links.items():
                actual += (1 if m[i][j] > 0 else -1)*sum(
                    A[i][a]*B[j][b] for a, b in edges)
            actual = actual/H - sum(M[i]-m[i][i] for i in range(3))
            assert actual <= score
            if test < 8:
                assert actual == score
            cases += 1
    print(cases, "copy and weight comparisons including 32 synchronous equalities")


if __name__ == "__main__":
    scalar_row()
    clocks()
    graphs()
