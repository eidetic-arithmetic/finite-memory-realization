#!/usr/bin/env python3
"""Finite and symbolic checks for gaussian-cuts.tex."""
from sympy import (I, Matrix, Rational, diag, eye, kronecker_product as tensor,
                   exp, log, simplify, sqrt, symbols, zeros)


def pair():
    X = Matrix([[0, 1], [1, 0]])
    Y = Matrix([[0, -I], [I, 0]])
    Z = diag(1, -1)
    c = [tensor(X, eye(2)), tensor(Y, eye(2)), tensor(Z, X), tensor(Z, Y)]
    L = I*c[0]*c[1]
    R = -I*c[2]*c[3]
    test = c[0]*c[3]
    for a,b in [(3,4), (5,12), (8,15), (7,24)]:
        t,s = a/sqrt(a*a+b*b), b/sqrt(a*a+b*b)
        J = Matrix([[0,t,s,0],[-t,0,0,s],[-s,0,0,-t],[0,-s,t,0]])
        assert J*J == -eye(4)
        D = sum((I*J[i,j]*c[i]*c[j] for i in range(4) for j in range(i+1,4)),
                zeros(4))
        Q = D*(D+2*eye(4))/8
        assert Q == Q.H and Q**2 == Q and Q.trace() == 1
        assert (L-R)*Q == zeros(4)
        assert (Q*L).trace() == t
        # h(t) = g(x) / s with g(x) = 1
        K = (t*eye(4)-L)/s
        assert (Q*K*K).trace() == 1
        assert (Q*(K*test-test*K)).trace() == 2
    print("Right and left plane equality, unit variance and signed commutator checked")


def tilt():
    x, r = symbols("x r", positive=True)
    p = 1/(1+exp(x))
    y = r*x/(1+r)
    q = 1/(1+exp(y))
    H = (1+r)*log(1+exp(-y))-r*log(1+exp(-x))
    D = (x-y)*q+log(1+exp(-x))-log(1+exp(-y))
    assert simplify(H.diff(r)+D) == 0
    assert simplify(H.diff(r,2)-q*(1-q)*(x-y)**2/(1+r)) == 0
    assert simplify(H+r*D-(log(1+exp(-y))+q*y)) == 0
    # Convexity after H/(1+r) >= q B and D <= q (x-y) B
    u, v = symbols("u v", positive=True)
    # q=1/(2+u), B=1/(1+v) in (0,1)
    Q = 1/(2+u)
    B = 1/(1+v)
    assert simplify(2*Q*B*Q*(1-Q)-(Q*B)**2
                    -Q**2*B*(u/(2+u)+v/(1+v))) == 0
    assert simplify(q-p-(exp(x)-exp(y))*p*q) == 0
    print("Tilt derivative, Hessian, entropy identity and convexity remainder checked")


def rates():
    A,s = symbols("A s", positive=True)
    r = sqrt(A/s)
    assert simplify(s*r+A*(2+1/r)-2*A-2*sqrt(A*s)) == 0
    m = Rational(1,24)*(Rational(1,2)+Rational(1,2))
    assert 12*m == Rational(1,2)
    print("Optimized exponent and channel coefficient checked")


if __name__ == "__main__":
    pair()
    tilt()
    rates()
