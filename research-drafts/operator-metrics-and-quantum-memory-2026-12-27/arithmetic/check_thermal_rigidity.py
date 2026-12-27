"""Exact sign, thermal extraction, parity and polar identities."""
from itertools import product
from functools import reduce

from sympy import I, Matrix, Rational as Q, SparseMatrix, diag, eye, expand, zeros


def multiply(*matrices):
    result = matrices[0]
    for other in matrices[1:]:
        result = (result*other).applyfunc(expand)
    return result


def amplitude_tests():
    # M_i = X_i U_i with X_i positive and U_i unitary.
    a = Matrix([[1, 2*I, 3], [1, 1, 0], [0, 0, 1]])
    b = Matrix([[1, I, 1], [-2*I, 1, 0], [1, I, -3]])
    x, y = a*a.H, b*b.H
    identity = eye(3)
    tests = 0
    for i, j in product(range(1, 7), repeat=2):
        v = Matrix([i, I, 1])
        w = Matrix([I, 2, j])
        u = identity - 2*v*v.H/(v.H*v)[0]
        z = identity - 2*w*w.H/(w.H*w)[0]
        assert u*u.H == z*z.H == identity
        gap = (multiply(x, y) + multiply(u.H, x, u, z.H, y, z) -
               multiply(x, u, z.H, y) - multiply(y, z, u.H, x)).trace()
        err = identity-u*z.H
        assert expand(gap) == multiply(x, err, y, err.H).trace()
        assert expand(gap) > 0
        tests += 1
    return tests


def kron(*args):
    def pair(x, y):
        return SparseMatrix(x.rows*y.rows, x.cols*y.cols, {
            (i*y.rows+k, j*y.cols+l): a*b
            for (i, j), a in x.todok().items()
            for (k, l), b in y.todok().items()
        })
    return reduce(pair, args)


def annihilator(n, i):
    a = zeros(1 << n)
    for s in range(1 << n):
        if (s >> i) & 1:
            sign = (-1)**((s & ((1 << i)-1)).bit_count())
            a[s ^ (1 << i), s] = sign
    return a


def extraction_tests(n):
    # n positive modes, one parity-odd residual sign bit.
    size = 1 << (n+1)
    out = 1 << n
    ident = eye(size)
    a = [annihilator(n+1, i) for i in range(n)]
    parity = diag(*[(-1)**s.bit_count() for s in range(size)])
    prefix = parity[:out, :out]
    residual = annihilator(n+1, n)
    flip = residual + residual.H
    assert flip*flip == ident
    assert flip*parity == -parity*flip

    columns = []
    for s in range(out):
        u = ident
        for j, op in enumerate(a):
            u = (op if s & (1 << j) else op*op.H)*u
        columns.append(u)
    w = Matrix.vstack(*columns)
    assert w.H*w == ident
    assert kron(prefix, parity)*w == w*parity
    assert kron(prefix, flip)*w == w*flip
    for j, op in enumerate(a):
        c = annihilator(n, j)
        assert kron(c, ident)*w == w*op
        assert kron(c.H, ident)*w == w*op.H

    cases = 0
    for shift in [1, 2]:
        energies = [2*i+shift for i in range(n)]
        base = [Q(1, 3**sum(e for i, e in enumerate(energies)
                           if s & (1 << i))) for s in range(out)]
        gamma = diag(*base)/sum(base)
        for sign in [Q(1, 2), Q(2, 7), Q(1)]:
            tau = diag(sign, 1-sign)
            state = kron(tau, gamma)
            vacuum = zeros(out)
            vacuum[0, 0] = 1
            d = w*state*w.H
            assert d == kron(gamma, tau, vacuum)
            p = (parity*state).trace()
            assert p == (2*sign-1)*(prefix*gamma).trace()
            for j, op in enumerate(a):
                assert op*state == 3**(-Q(energies[j]))*state*op
                indices = [s for s in range(size) if not s & (1 << j)]
                others = [s | (1 << j) for s in indices]
                block = state.extract(indices, indices)
                occupied = state.extract(others, others)
                assert occupied == block*Q(1, 3**energies[j])
                assert state.extract(others, indices).is_zero_matrix
                cases += 1
    return cases


if __name__ == "__main__":
    print("polar identities", amplitude_tests())
    print("extraction and occupation tests", sum(extraction_tests(n) for n in range(1, 4)))
