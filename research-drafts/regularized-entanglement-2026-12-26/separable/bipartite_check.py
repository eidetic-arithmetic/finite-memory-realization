"""Exact finite tests of the two-control, transpose and flag identities.

The small phase permutations here test algebraic identities. They are
not the compressed large gates of the existence theorem.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from sympy import I, Matrix, SparseMatrix, eye, expand, zeros, kronecker_product


def split(index, d):
    a, b = divmod(index, 2*d)
    return a//d, b//d, a % d, b % d


def join(a, b, x, y, d):
    return (a*d+x)*(2*d)+b*d+y


def controls(d):
    q = 2*d
    L = q*q
    V = zeros(d*d)
    for x, y in product(range(d), repeat=2):
        V[((x+y) % d)*d + (x-y) % d, x*d+y] = I**((x*y+x+2*y) % 4)
    assert V.H*V == eye(d*d)
    C = zeros(q, q)
    C[:d, d:] = eye(d)
    W = zeros(L, L)
    for i, j in product(range(d*d), repeat=2):
        r, s = join(0, 0, *divmod(i, d), d), join(1, 1, *divmod(j, d), d)
        W[r, s] = V[i, j]
        W[s, r] = V[i, j].conjugate()
    assert W == W.H
    assert W.trace() == 0 and (W*W).trace() == 2*d*d
    assert W*W == (kronecker_product(C*C.H, C*C.H) + kronecker_product(C.H*C, C.H*C))
    for i, j in product(range(q), repeat=2):
        assert sum(W[q*i+k, q*j+k] for k in range(q)) == 0
        assert sum(W[q*k+i, q*k+j] for k in range(q)) == 0
    WG = Matrix(L, L, lambda i, j: W[q*(i//q)+j % q, q*(j//q)+i % q])
    assert WG == WG.H and WG*WG == (kronecker_product(C*C.H, C.H*C)
                                    + kronecker_product(C.H*C, C*C.H))
    # Validate every nonzero entry of every control-string sector below.
    # The counts also preclude untested nonzero entries.
    terms = SparseMatrix(W).todok()
    count = 0
    for n in range(1, 4):
        seen = {}
        for word in product(terms, repeat=n):
            a, b, x, y = zip(*(split(i, d) for i, j in word))
            c, f, z, w = zip(*(split(j, d) for i, j in word))
            assert a == b and c == f and all(s+t == 1 for s, t in zip(a, c))
            seen[a] = seen.get(a, 0) + 1
            expected = prod((V[r*d+s, u*d+v] if sign == 0 else
                             V[u*d+v, r*d+s].conjugate())
                            for r, s, u, v, sign in zip(x, y, z, w, a))
            assert prod(terms[ij] for ij in word) == expected
            count += 1
        assert len(seen) == 2**n and set(seen.values()) == {d**(2*n)}
    print("Mixed-orientation entries", d, count)


def vectorize():
    # Unnormalized Gaussian-integer inputs and outputs with complex phases.
    # The transpose in the second slot matters.
    def sample(rows, cols, t):
        return Matrix(rows, cols, lambda i, j:
                      (3*i+j*t+3) % 5-2 + I*((i*t-2*j) % 7-3))
    checks = mismatches = 0
    for t in range(1, 20):
        A, B = sample(2, 2, t), sample(3, 2, t+1)
        K = kronecker_product(A, B)
        X, Y = sample(4, 2, t+3), sample(6, 2, t+7)
        X, Y = (X*X.H).applyfunc(expand), (Y*Y.H).applyfunc(expand)
        v = Matrix(list(K))
        e = expand((Y*K*X*K.H).trace())
        assert e == expand((v.H * kronecker_product(Y, X.T)*v)[0])
        mismatches += e != expand((v.H * kronecker_product(Y, X)*v)[0])
        # Check reordering to the two laboratories.
        out = kronecker_product(Matrix(list(A)), Matrix(list(B)))
        for i, j, a, b in product(range(2), range(3), range(2), range(2)):
            assert v[(i*3+j)*4+a*2+b] == out[(i*2+a)*6+j*2+b]
        checks += 1
    assert mismatches
    print("Rectangular product Kraus identities, failures without transpose",
          checks, mismatches)


def flags():
    count = 0
    for n, i in product(range(1, 36), range(11)):
        p = Q(i, 10)
        law = [comb(n, k)*p**k*(1-p)**(n-k) for k in range(n+1)]
        assert sum(law) == 1
        u = sum(max(k, n-k)*pk for k, pk in enumerate(law))
        v = sum(min(k, n-k)*pk for k, pk in enumerate(law))
        assert u+v == n
        delta = u-n*max(p, 1-p)
        assert delta >= 0 and delta**2 <= n*p*(1-p)
        for j in range(11):
            pair = 1+Q(j, 10)
            assert max(u, v*pair) <= (u-v)+pair*v
            if 2*p == 1:
                assert ((u-v)+pair*v) - pair*n/2 == delta*(2-pair)
            count += 1
    print("Exact flag bounds", count)


if __name__ == "__main__":
    controls(3)
    vectorize()
    flags()
