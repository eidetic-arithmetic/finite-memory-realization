"""Exact finite identities in exponential.tex. Needs SymPy."""
from itertools import combinations, product
from random import Random

import sympy as sp

rng = Random(12028)
m = 12
z = sp.zeros(3, 1)
e = [sp.eye(3)[:, i] for i in range(3)]


def F(x, y):
    return sum((x[i] * y[i])**2 + (x[i-1] * y[i])**2 for i in range(3)) - \
        2*sum(x[i]*y[i]*x[j]*y[j] for i, j in combinations(range(3), 2))


def degree_two(x, y):
    u = list(x) + list(y)
    return [1] + u + [a*b for i, a in enumerate(u) for b in u[:i+1]]


def check_zeros():
    points = []
    for t in product((-1, 0, 1), repeat=3):
        points.extend([(z, t), (t, z)])
    points.extend((x, y) for x in e for y in e if F(x, y) == 0)
    points.extend((s, s) for s in product((-1, 1), repeat=3))
    assert all(F(x, y) == 0 for x, y in points)
    assert F(e[0], e[1]) == 1
    rows = [degree_two(x, y) for x, y in points]
    rank = sp.Matrix(rows).rank()
    assert sp.Matrix(rows + [degree_two(e[0], e[1])]).rank() == rank
    print("Quadratic evaluation rank before and after adjoining test:", rank)


def phi(a):
    i, j = [], []
    for h in range(0, m, 4):
        x, y, z0, w = a[h:h+4]
        i.extend([-y, x, -w, z0])
        j.extend([-z0, w, x, -y])
    return sp.Matrix([list(a), i, j])


def check_slope():
    t = sp.Matrix(sp.symbols("t:3"))
    u = sp.Matrix(sp.symbols("u:12"))
    M = (phi(u).T * t).jacobian(u)
    assert (M.T*M - t.dot(t)*sp.eye(m)).expand().is_zero_matrix
    assert sp.factor(M.det() - t.dot(t)**6) == 0
    print("Slope determinant is the sixth power of squared frequency.")


def vec(d):
    return sp.Matrix([sp.Rational(rng.randint(-3, 3), 16) for _ in range(d)])


def packet():
    return vec(3), vec(m), vec(m)


def U(p0, p1):
    (x0, z0, a0), (x1, z1, a1) = p0, p1
    return x1-x0 + phi(a1-a0)*(z1-z0)


def embedding(p0, p1, sign):
    (x0, z0, a0), (x1, z1, a1) = p0, p1
    u = sp.Matrix([1, *list(x0-sign*phi(a0)*z0), *list(z0), *list(a0)])
    assert len(u) == 28
    affine = u[0]*(sign*x1 + phi(a1)*z1) - sign*u[1:4, :] - \
        phi(a1)*u[4:16, :] - phi(u[16:, :])*z1
    return affine


def check_packets():
    for _ in range(40):
        w, v, a, r = vec(3), vec(3), vec(m), vec(m)
        z0, z1 = vec(m), vec(m)
        p0 = (w-phi(r)*z0, z0, a)
        p1 = (w+v-phi(r)*z1, z1, a+r)
        assert U(p0, p1) == v
        x0, x1, y0, y1 = [packet() for _ in range(4)]
        assert embedding(x0, x1, 1) == U(x0, x1)
        assert embedding(y0, y1, -1) == U(y1, y0)
        dx, dz, da = [y1[j]-y0[j]-x1[j]+x0[j] for j in range(3)]
        assert U(y0, y1) - U(x0, x1) == dx + phi(x1[2]-x0[2])*dz + phi(da)*(y1[1]-y0[1])
    print("40 slope recoveries, 28-dimensional embeddings and error identities.")


def check_cholesky():
    t = sp.Symbol("t", real=True)
    def chol(n):
        D = [1+t*t+(i+1)*t**2 for i in range(n)]
        J = sp.Matrix(n, n, lambda i, j: 0 if i < j else D[i] if i == j else
                      rng.randint(-3, 3) + rng.randint(-2, 2)*sp.I*t)
        Q = J*J.H
        numerator = sp.zeros(n)
        for j in range(n):
            root = sp.prod(D[:j]) * sp.prod(D[:j+1])
            for i in range(j, n):
                minor = Q.extract([*range(j), i], range(j+1)).det(method="berkowitz")
                assert sp.expand(minor - root * J[i, j]) == 0
                numerator[i, j] = sp.expand(minor)
        return numerator
    a, b = chol(4), chol(4)
    degree = max(sp.degree(sp.expand(p), t) for p in a.H * b)
    assert degree <= 2 * 4 * 4
    print("Two polynomial Cholesky arrays. Product numerator degree:", degree)



def check_protocol():
    partitions = 0
    for k in range(2, 7):
        # Treat each endpoint as three symbols for the finite cut test.
        word = []
        for h in range(k):
            word.extend([(h, h % 2)]*3 + [(h, 1-h % 2)]*3)
        ends = [0] + [6*h + 3 for h in range(k)] + [6*k]
        for j in range(k+1):
            assert {side for _, side in word[ends[j]:ends[j+1]]} == {j % 2}
        for cuts in combinations(range(1, len(word)), k-1):
            assert len({word[x][0] for x in cuts if x % 6 != 0}) < k
            partitions += 1
    for b in range(1, 9):
        vals = set()
        for signs in product((-1, 1), repeat=b):
            x = sp.Integer(0)
            for sig in signs:
                x = (x+sig)/2
            vals.add(2**b * x)
        assert vals == set(range(1-2**b, 2**b, 2))
    print("Phase partitions:", partitions, "and dyadic midpoints through 8 signs.")


if __name__ == "__main__":
    check_zeros()
    check_slope()
    check_packets()
    check_cholesky()
    check_protocol()
