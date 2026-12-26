"""Exact finite identities in stages.tex. Needs SymPy."""
from itertools import product
from random import Random

import sympy as sp

rng = Random(1708)


def matrix(rows, cols):
    return sp.Matrix(rows, cols, lambda i, j: rng.randint(-3, 3))


def check_blocks(r, j, d):
    h = r**j
    t = sp.Rational(1, 11)
    J = matrix(h*d, h*d)
    partials = [matrix(h*d, h*d) for _ in range(r-1)]
    H = matrix(d, d)
    H = H*H.T
    blocks = [J/t, *partials]
    order = [(u*h + i)*d + v for i in range(h) for u in range(r) for v in range(d)]
    stacked = sp.Matrix.vstack(*blocks).extract(order, range(h*d))
    Y = stacked*stacked.T
    for _ in range(8):
        x = matrix(h, 1)
        v = matrix(r-1, 1)
        V = sp.kronecker_product(x, sp.eye(d))
        U = sp.kronecker_product(x, sp.Matrix.vstack(sp.ones(1, 1), v), sp.eye(d))
        Jt = J.copy()
        for i in range(r-1):
            Jt += t*v[i]*partials[i]
        assert V.T*Jt == t*U.T*stacked
        assert sp.trace(V.T*Jt*Jt.T*V*H) == t*t*sp.trace(U.T*Y*U*H)


def check_scales():
    q = sp.Rational
    T = q(9, 10)
    N = q(-1, 100)
    assert q(5, 2)*T + N/2 > q(11, 5)
    assert 1-T > -N
    assert T+2*N+2*(1-T) > 1+q(1, 20)
    for p in range(1, 5):
        assert q(p, 2) < q(5, 2) < 3
        for D in range(0, 201):
            sigma = q(1, 200*(D+1))
            assert sigma * D < -N
            assert 0 < sigma < q(1, 20)


def check_grid():
    for r in range(2, 6):
        grid = [sp.Matrix([1, *row]) for row in product((-1, 0, 1), repeat=r-1)]
        gram = sum((x*x.T for x in grid), sp.zeros(r))
        assert gram == sp.diag(3**(r-1), *([2*3**(r-2)]*(r-1)))
        assert sp.Matrix([[1, x, x*x] for x in (-1, 0, 1)]).det() != 0


if __name__ == "__main__":
    for args in [(2, 0, 4), (3, 1, 3), (3, 2, 2), (5, 1, 2)]:
        check_blocks(*args)
    check_scales()
    check_grid()
    print("32 exact block readings, scale inequalities, grid spanning and interpolation.")
