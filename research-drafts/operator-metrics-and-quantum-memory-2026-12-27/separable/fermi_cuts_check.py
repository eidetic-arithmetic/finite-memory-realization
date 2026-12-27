"""Exact finite checks for fermi-cuts.tex. Requires SymPy."""
from itertools import permutations
from sympy import (I, Matrix, Rational as Q, diag, eye, kronecker_product,
                   simplify, sqrt, symbols, zeros)


def test_join():
    """Conjugate reflection and involution, including a change of node frame."""
    x = symbols('x', real=True)
    h = 2*x/(1+x**2)
    k = (1-x**2)/(1+x**2)
    sign = Matrix([[h, I*k], [-I*k, -h]])
    assert (sign**2-eye(2)).applyfunc(simplify) == zeros(2)
    assert sign.H == sign and sign.subs(x, -x).conjugate() == -sign
    swap = Matrix([[0, 1], [1, 0]])
    frame = Matrix([[1, I], [1, -I]])/sqrt(2)
    assert swap*frame.conjugate() == frame and frame.H*frame == eye(2)
    unitary = diag(frame, frame)*Matrix([[3, 0, 4, 0], [0, 4, 0, 3],
                                       [-4, 0, 3, 0], [0, -3, 0, 4]])/5
    sigma = unitary*diag(sign, sign.subs(x, x/2))*unitary.H
    real_form = diag(swap, swap)
    assert (real_form*sigma.subs(x, -x).conjugate()*real_form
            + sigma).applyfunc(simplify) == zeros(4)


def test_positive():
    """A finite compression with off-block mixing. Test every operator entry."""
    X = Matrix([[0, 1], [1, 0]])
    Y = Matrix([[0, -I], [I, 0]])
    Z = diag(1, -1)
    gammas = [kronecker_product(X, eye(2)), kronecker_product(Y, eye(2)),
              kronecker_product(Z, X), kronecker_product(Z, Y)]
    def gamma(u):
        return sum((u[j]*gammas[j] for j in range(4)), zeros(4))

    J = Matrix([[0, 1], [-1, 0]])
    w = Matrix([2, -1, 3, -2, 4, 1])
    U = eye(6)-2*w*w.T/(w.T*w)[0]
    rates = (2, 8, 18)
    H = I*U*diag(*(v*J for v in rates))*U.T
    absolute = U*diag(*(v*eye(2) for v in rates))*U.T
    columns = [U[:, 2*j:2*j+2]*Matrix([1, I])*(j+1) for j in range(3)]
    assert sum((u*u.H for u in columns), zeros(6)).expand() == (absolute-H)/2
    for u in columns:
        assert ((absolute+H)*u).expand() == zeros(6, 1)
    lhs = sum((H[i, j]*gammas[i]*gammas[j]
               for i in range(4) for j in range(4)), zeros(4))/4
    offset = absolute[:4, :4].trace()/4
    rhs = sum((gamma(u).H*gamma(u) for u in columns), zeros(4))/2
    assert (rhs-lhs-offset*eye(4)).expand() == zeros(4)


def test_pairing():
    up, down = (1, 1, 3, 7, 9, 11), (1, 3, 3, 5, 13, 15)
    b = lambda z: Q(1, z+1)
    cost = lambda other: sum(max(b(i), b(j)) for i, j in zip(up, other))/24
    assert cost(down) == min(cost(perm) for perm in permutations(down))
    A = sum(map(b, up+down))/48
    assert cost(down)-A == sum(abs(b(i)-b(j)) for i, j in zip(up, down))/48
    for a in (A, cost(down), Q(1, 48)):
        s = 2*a+2*sqrt(a)
        q = s/(2*a)
        assert simplify(-(q-1)*s+(q*q-1)*a+1) == 0
    for z in set(up+down):
        R = 2**9
        assert (Q(1, R**z)/(1-Q(1, 2**z))) <= Q(2, R**z)
        assert (Q(1, R**(z+1))/(1-Q(1, 2**(z+1)))) <= Q(2, R**(z+1))


def test_sequential():
    vec = Matrix([1, 2*I, -2])/3
    P = [eye(3)-w*w.H/(w.H*w)[0] for w in map(Matrix,
         ([2, I, 1], [1, -I, 2], [1, 1, I], [1, 1, -1]))]
    assert all(q**2 == q and q.H == q for q in P)
    assert P[0]*P[1] != P[1]*P[0]
    norm2 = lambda v: (v.H*v)[0].expand()
    O = Matrix([[1, -I, 2], [1, 1, 0]])
    for order in permutations(P):
        vs = [vec]
        T = 0
        for Q1 in order:
            vs = [q*v for q in (Q1, eye(3)-Q1) for v in vs]
            T += norm2(vec-Q1*vec)
            loss = 1-norm2(vs[0])
            err = norm2(vec-vs[0])
            assert sum(norm2(v) for v in vs) == 1
            assert (err+loss)**2 <= 4*T*loss
            assert sum(norm2(O*v) for v in vs) <= (
                2*norm2(O*vec)+12*(O.H*O).trace()*T)


if __name__ == "__main__":
    test_join()
    test_positive()
    test_pairing()
    test_sequential()
    print("Exact checks passed for joined signs, compressed squares, "
          "720 matchings, rate identities and 24 projection orders.")
