"""Independent exact checks for the four by five code. Python 3.10+ stdlib.

The last column z of the positive specialization is divided by i, and the
last generator of S is multiplied by two. Neither changes a complex span.
All other matrices here are real. Arithmetic is over the rationals.
"""
from fractions import Fraction
from itertools import product


if not __debug__:
    raise RuntimeError("Run with assertions enabled")


class Poly(dict):
    """Sparse bivariate polynomials with integer coefficients."""
    def __add__(self, other):
        r = Poly(self)
        for m, a in other.items():
            r[m] = r.get(m, 0)+a
        return Poly((m, a) for m, a in r.items() if a)

    def __neg__(self):
        return Poly((m, -a) for m, a in self.items())

    def __sub__(self, other):
        return self+(-other)

    def __mul__(self, other):
        p = Poly()
        for (i, j), a in self.items():
            p += Poly(((k+i, l+j), a*b) for (k, l), b in other.items())
        return p


def rank(rows):
    base = {}
    for row in rows:
        r = list(map(Fraction, row))
        for i in range(len(r)):
            a = r[i]
            if not a:
                continue
            if i not in base:
                base[i] = [c/a for c in r]
                break
            r = [c-a*x for c, x in zip(r, base[i])]
    return len(base)


def coords(p, n):
    assert all(0 <= i <= n and 0 <= j <= n for i, j in p)
    return [(-1)**j * p.get((i, n-j), 0) for i in range(n+1) for j in range(n+1)]


def transpose(A, d):
    return [A[j*d+i] for i in range(d) for j in range(d)]


def eye(d):
    return [int(i == j) for i, j in product(range(d), repeat=2)]


def window(A, i, j):
    # U_i^t A U_j using the physical 4 by 5 coordinate windows.
    m = [0]*25
    for a, b in product(range(4), repeat=2):
        m[(i+a)*5+(j+b)] = A[a*4+b]
    return m


x, y, u = (Poly({pair: 1}) for pair in ((1, 0), (0, 1), (0, 0)))
D, v, w = x-y, x+y, x*y
R1 = [u, v, w]
R2 = [a*b for i, a in enumerate(R1) for b in R1[i:]]


def windows():
    for i, j in product(range(4), repeat=2):
        p = Poly({(i, j): 1})
        A = coords(p, 3)
        assert window(A, 0, 1) == coords(-p, 4)
        assert window(A, 1, 0) == coords(p*w, 4)
        assert [a-b for a, b in zip(window(A, 0, 0), window(A, 1, 1))] == coords(v*p, 4)
    print("All 48 code equations on 16 independent matrix units passed.")

def physical():
    # The last generator is twice I minus the two opposite corner units.
    last = u-w*w*w + D*(u*w+u*w-v*v) + D*(u*w+u*w-v*v)
    z = v*(u+w*w*w)
    members = [p*r for p in (D*v, v*v) for r in R1]+[last]
    S = [coords(p, 3) for p in members]
    assert rank(S) == 7 == rank(S+[transpose(row, 4) for row in S])
    assert S[-1] == [2*a-int(i in (3, 12)) for i, a in enumerate(eye(4))]
    # Direct sum of diagonal entries 2 and the corner block with eigenvalues 1,3.
    W = [coords(p*r, 4) for p in (D*v, v*v) for r in R2]
    W += [coords(last*r, 4) for r in R1]+[coords(z, 4)]
    assert rank(W) == 16 == rank(W+[transpose(row, 5) for row in W])
    assert all(sum(A[i*6] for i in range(5)) == 0 for A in W)
    assert rank(W + [coords(p*r, 4) for p in members for r in R1]) == 16
    print("Physical specialization passed. The two systems have dimensions 7 and 9.")


def left_witness():
    f = v+w*w
    g = u
    terms = [g, D*v, f, D*v*v, f*v, D*v*w, f*w]
    order = [0, 2, 1, 3]
    assert rank([coords(p, 3) for p in terms]) == 7
    for k, p in enumerate(terms):
        for i, j in product(range(4), repeat=2):
            degree = order[i]+order[j]
            if degree >= k:
                assert bool(p.get((i, j), 0)) == (degree == k)
    print("Left witness passed. Every leading antidiagonal is complete.")


def right_witness():
    # Symbolic constant and linear coefficients in the divided column.
    f0, f1, g, z = u*v, w*w, v*v*w, v*v*v*v
    assert f0*v*w-g*u == Poly() and f1*v*w == v*w*w*w
    limit = [p*r for p in (D*v, f0) for r in R2]+[g*v, g*w, v*w*w*w, z]
    W = [coords(p, 4) for p in limit]
    assert rank(W) == len(W) == 16
    for A in W:
        for k in range(-4, 5):
            assert sum(A[i*5+j] for i, j in product(range(5), repeat=2) if i-j == k) == 0
    print("Right witness passed. The divided family has rank 16 and annihilates Toeplitz 5.")


def classical():
    Z = (1, -1, 1, -1)
    for k in range(-3, 4):
        entries = [(i, j) for i, j in product(range(4), repeat=2) if i-j == k]
        assert all(Z[i]*Z[j] == (1 if not k % 2 else -1) for i, j in entries)
        assert sum(Z[i] for i, j in entries if i == j) == 0
    assert sum(k % 2 == 0 for k in range(-3, 4)) == 3
    print("Classical specialization passed. Toeplitz parity dimensions are 3 and 4.")


if __name__ == "__main__":
    classical()
    windows()
    physical()
    left_witness()
    right_witness()
