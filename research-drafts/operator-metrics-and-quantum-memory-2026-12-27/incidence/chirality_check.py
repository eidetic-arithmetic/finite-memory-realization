#!/usr/bin/env python3
"""Exact finite diagnostics for chirality.tex."""
from sympy import I, Matrix, Rational, diag, eye, kronecker_product as tensor, zeros


def pair():
    X = Matrix([[0, 1], [1, 0]])
    Y = Matrix([[0, -I], [I, 0]])
    Z = diag(1, -1)
    M = [tensor(X, eye(2)), tensor(Y, eye(2)), tensor(Z, X), tensor(Z, Y)]
    t, s = Rational(3, 5), Rational(4, 5)
    J = Matrix([[0, t, s, 0], [-t, 0, 0, s], [-s, 0, 0, -t], [0, -s, t, 0]])
    assert J**2 == -eye(4)
    for a in range(4):
        for b in range(4):
            assert M[a]*M[b]+M[b]*M[a] == 2*int(a == b)*eye(4)
    P = I*M[0]*M[1]
    U = M[0]*M[3]
    assert U.H == -U
    T = sum((I*J[a,b]*M[a]*M[b] for a in range(4) for b in range(a+1,4)), zeros(4))
    Q = T*(T+2*eye(4))/8
    assert Q == Q.H and Q.trace() == 1 and Q**2 == Q
    assert Matrix(4, 4, lambda a,b:(Q*M[a]*M[b]).trace()) == eye(4)-I*J
    assert (Q*(P*U-U*P)).trace() == -2*s
    assert (Q*U).trace() == 0
    assert ((-P+t*eye(4)-s*U)*Q).is_zero_matrix
    print("Two-spin covariance and commutator sign verified")


def nested_cuts():
    p = Matrix([j**2-7*j+1 + I*(j**3-17*j+2) for j in range(16)])
    vectors = []
    for j in range(4):
        a = 2**j
        b = 16//a
        T = p.reshape(a,b)
        left = (T*T.H).expand()
        right = (T.T*T.conjugate()).expand()
        f = lambda r: r**2+(2*j-1)*r+3*eye(r.rows)
        u = tensor(f(left),eye(b))*p
        u = u.expand()
        assert (u-tensor(eye(a),f(right))*p).expand() == zeros(16,1)
        vectors.append(u-p*((p.H*u)[0].expand()/(p.H*p)[0].expand()))
    m = Matrix.hstack(*vectors)
    gram = (m.H*m).expand()
    assert gram == gram.T and gram.rank() == 3
    z = Matrix([1,I,-1,-I])
    assert ((z.H*gram*z)[0]-(z.T*gram*z.conjugate())[0]).expand() == 0
    print("Nested spectral Gram identity verified on complex vector")


def signs():
    # Bilinear sum over the two real channels. Same-center peaks cancel.
    basis = Matrix([[1,-I],[1,I]])
    assert basis*basis.T == Matrix([[0,2],[2,0]])
    # Frequencies in units of pi/N on a doubled circle.
    N = 200
    for pole in (0, 42, 108, N):
        peaks = [(pole+t,-pole+u) for t in (1,3,5) for u in (1,3,5)]
        sums = {(p+q) % (2*N) for p,q in peaks}
        assert sums == {2,4,6,8,10}
        assert not sums.intersection({(-s)%(2*N) for s in sums})
    print("Opposite-center pairing and cyclic phase checked")


def count():
    up, down = [1,1], [1,3]
    for p,q in [(up,down), ([1,5,7,11], [3,3,9,9]), ([3,7], [3,7])]:
        u = [Rational(1,z+1) for z in p]
        d = [Rational(1,z+1) for z in q]
        ends = sorted(set([0]+u+d))
        integ = sum((h-l)*max(sum(int(bool(x>l)) for x in row) for row in (u,d))
                    for l,h in zip(ends,ends[1:]))
        V = sum(max(x,y) for x,y in zip(u,d))/12
        assert integ == 12*V
        assert V == (sum(u+d)+sum(abs(x-y) for x,y in zip(u,d)))/24
        if p == up:
            assert V == Rational(1,12) and sum(u+d)/24 == Rational(7,96)
    print("Scale count and unbalanced example verified")


if __name__ == "__main__":
    pair()
    nested_cuts()
    signs()
    count()
