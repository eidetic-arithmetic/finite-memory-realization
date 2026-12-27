"""Exact finite checks for the proof of flow-embeddings.tex.

The proof uses Haagerup spaces and ultraproducts. These tests concern
the finite identities in the proof, not those infinite-dimensional inputs.
"""

from fractions import Fraction as Q
from itertools import product
from random import Random

import sympy as sp


def rational_matrix(d, k, rng):
    return sp.Matrix(d, k, lambda i, j: rng.randrange(-3, 4))


def pinching(ys):
    """Both Jensen steps, including a noncommuting Gram matrix."""
    n = len(ys)
    signs = list(product((-1, 1), repeat=n))
    d, k = ys[0].shape
    Y = sp.Matrix.vstack(*ys)
    G = Y*Y.T
    D = Y.T*Y
    Dp = sp.diag(*[y*y.T for y in ys])
    A = [sum((s*y for s, y in zip(e, ys)), sp.zeros(d, k)) for e in signs]
    squares = [a.T*a for a in A]
    us = [sp.diag(*(s*sp.eye(d) for s in e)) for e in signs]
    rotated = [u*G*u.T for u in us]
    assert sum(squares, sp.zeros(k)) == len(signs)*D
    assert sum(rotated, sp.zeros(n*d)) == len(signs)*Dp
    for q in (2, 3):
        t = sum((a**q).trace() for a in squares) / len(signs)
        b = sum(((y*y.T)**q).trace() for y in ys)
        assert t >= (D**q).trace() == (G**q).trace() >= b
    # At q=2 compute both exact squared defects.
    assert sum(((a-D)**2).trace() for a in squares) == (
        sum((a*a).trace() for a in squares)-len(signs)*(D*D).trace())
    assert sum(((g-Dp)**2).trace() for g in rotated) == (
        len(signs)*((G*G).trace()-(Dp*Dp).trace()))
    return (D*D).trace() == (Dp*Dp).trace()


def strict_inverse(X, Y, s):
    I = sp.eye(X.rows)
    U, V = X+s*I, Y+s*I
    A, B = U.inv(), V.inv()
    L = A+B-4*(U+V).inv()
    R = (A-B)*(A+B).inv()*(A-B)
    assert L == R
    assert L.is_positive_semidefinite
    assert (L.trace() == 0) == (X == Y)


def refine(rng, n):
    # Two arbitrary vector decompositions of a finite positive measure.
    x = [rng.randrange(7) for _ in range(n)] + [0]
    def split(k):
        cols = []
        for t in x:
            w = [rng.randrange(1, 8) for _ in range(k)]
            cols.append([Q(t*b, sum(w)) for b in w])
        return list(zip(*cols))

    a, b = split(4), split(7)
    ab = [[[z*w/t if t else Q(0) for z, w, t in zip(u, v, x)]
           for v in b] for u in a]
    assert [tuple(map(sum, zip(*row))) for row in ab] == a
    assert [tuple(map(sum, zip(*col))) for col in zip(*ab)] == b
    # Scalar defects have the same sign under every cut. Test both orders.
    for r in [1, -1]:
        def mass(v):
            # squared l2 divided by l1 is subadditive and homogeneous.
            return 2*sum(v)+r*sum(z*z for z in v)/sum(v) if sum(v) else Q(0)
        defects = [sum(map(mass, row))-mass(u) for row, u in zip(ab, a)]
        assert all(r*y >= 0 for y in defects)
        assert abs(sum(defects)) == sum(map(abs, defects))


def resolvent(n):
    # Discrete exponential smoothing on a periodic flow, time step log 2.
    P = sp.zeros(n)
    for j in range(n):
        P[(j+1) % n, j] = 1
    I = sp.eye(n)
    R = sum((P**(-j)/sp.Integer(2)**(j+1) for j in range(n)),
            sp.zeros(n))/(1-sp.Rational(1, 2)**n)
    assert P*R == R*P
    assert P*R-R/2 == P/2
    assert sp.ones(1, n)*R == sp.ones(1, n)
    assert min(R) >= 0


def main():
    rng = Random(27122026)
    for i in range(1, 5):
        # Rectangular input units on mutually disjoint supports.
        assert pinching([sp.eye(i)[:, j]*sp.eye(i)[j, :] for j in range(i)])
        assert not pinching([rational_matrix(2, 3, rng) for _ in range(i+1)])
    for i in range(1, 13):
        a, b = (rational_matrix(3, 4, rng) for _ in range(2))
        x, y = a*a.T, b*b.T
        assert x*y != y*x
        strict_inverse(x, y, sp.Rational(i, 5))
        strict_inverse(x, x, sp.Rational(i, 5))
        refine(rng, i)
        resolvent(i)
    print('8 double pinchings, 24 resolvent inequalities, 12 common refinements, '
          '12 periodic smoothings OK')


if __name__ == '__main__':
    main()
