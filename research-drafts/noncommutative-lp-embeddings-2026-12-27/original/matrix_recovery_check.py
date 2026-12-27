"""Fourth-moment and Gram identities from matrix-recovery.tex."""
from fractions import Fraction as Q
from itertools import permutations, product
from random import Random

import numpy as np
import sympy as sp


def tr4(x):
    return int(((x.T@x)**2).sum())


def array_checks(rng):
    y = np.array([rng.randrange(-3, 4) for _ in range(3*3*2*2)],
                 dtype=np.int64).reshape(3, 3, 2, 2)
    a, b = np.array([1, 2, 2]), np.array([2, 1, 2])
    z = y*a[:, None, None, None]*b[None, :, None, None]
    square_left = sum(t@t.T for row in z for t in row)
    square_right = sum(t.T@t for row in z for t in row)
    plus = np.block([list(row) for row in z])
    minus = np.block([list(row) for row in z.transpose(1, 0, 2, 3)])
    estimates = [int((square_left**2).sum()), int((square_right**2).sum()),
                 tr4(plus), tr4(minus)]
    avg = sum(tr4(np.einsum('i,j,ijkl->kl', e, f, z))
              for e in product((-1, 1), repeat=3)
              for f in product((-1, 1), repeat=3))
    assert avg >= 64*max(estimates)
    assert avg <= 64*9*max(estimates)
    # Two-stage computation of the left product and reversal.
    for w in (y, y.transpose(0, 1, 3, 2)):
        rows = [np.hstack([b[j]*t for j, t in enumerate(r)]) for r in w]
        gram = sum(a[i]**2*(t.T@t) for i, t in enumerate(rows))
        blocks = np.block([[a[i]*a[l]*sum(
            b[j]**2*(w[i, j]@w[l, j].T) for j in range(3))
            for l in range(3)] for i in range(3)])
        assert int((gram**2).sum()) == int((blocks**2).sum())
        for i, l in product(range(3), repeat=2):
            assert np.array_equal(blocks[2*i:2*i+2, 2*l:2*l+2],
                                  a[i]*a[l]*(rows[i]@rows[l].T))
    return estimates[2] != estimates[3]


def rank_one_checks():
    # Two matrix indices, two word weights per index. Uniform probabilities.
    J = np.array([[0, -1], [1, 0]], dtype=np.int64)
    T = np.array([[1, 0], [0, -1]], dtype=np.int64)
    u = [np.eye(2, dtype=np.int64), J, T, J@T]
    for g, h, pi in product(u, u, permutations(range(2))):
        W = np.kron(np.eye(2, dtype=np.int64)[list(pi)], g.T@h)
        assert np.array_equal(W.T@W, np.eye(4))
    total = Q(0)
    for signs in product((-1, 1), repeat=8):
        row = np.hstack([sum(signs[j+4]*u[j] for j in (2*i, 2*i+1))
                         for i in range(2)])
        col = np.vstack([sum(signs[j]*u[j].T for j in (2*i, 2*i+1))
                         for i in range(2)])
        X = col@row
        # Divide entries by 4, trace by 2.
        h2 = Q(int((X**2).sum()), 2*16)
        h4 = Q(tr4(X), 2*256)
        assert h4 >= h2**2
        total += h2
    assert total == 256


def test_jensen():
    # Exact trace square-root concavity on two noncommuting 2x2 tests.
    # tr sqrt(A) = sqrt(tr A + 2 sqrt(det A)).
    x = sp.Matrix([[1, 2], [0, 1]])
    y = sp.Matrix([[2, 0], [1, 1]])
    a, b = x.T*x, y.T*y
    assert a*b != b*a

    def ts(z):
        return sp.sqrt(z.trace()+2*sp.sqrt(z.det()))

    for r in [sp.Rational(1, 4), sp.Rational(1, 2)]:
        assert ts(r*a+(1-r)*b) > r*ts(a)+(1-r)*ts(b)


def main():
    rng = Random(6327)
    assert sum(array_checks(rng) for _ in range(10)) >= 8
    rank_one_checks()
    test_jensen()
    print('10 double-sign arrays, 20 iterated Gram tests, '
          '256 rank-one trials and 2 strict Jensen tests OK')


if __name__ == '__main__':
    main()
