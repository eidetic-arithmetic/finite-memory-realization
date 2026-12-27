#!/usr/bin/env python3
"""Exact small tests for arbitrary-sum.tex (SymPy)."""
from itertools import product
from math import lcm

from sympy import Matrix, Rational, diag, eye, kronecker_product, log
from sympy import simplify, sqrt, symbols, zeros

I = eye(2)
P = diag(1, 0)
W = Matrix([[3, -4], [4, 3]]) / 5
Q = W*P*W.T
BITS = (0, 1)


def norm2(a):
    return simplify((a.H*a).trace())


def cells():
    # One repeated affine row on a two-qubit sign register.
    plus = Matrix([1, 1, 1, 1])/2
    minus = Matrix([1, 1, -1, -1])/2
    pp = kronecker_product(plus*plus.T, I)
    pm = kronecker_product(minus*minus.T, I)
    for b in (I-Q, Q):
        d = diag(P, I-P, Q, b)
        for v in range(4):
            block = slice(2*v, 2*v+2)
            assert (pp*d*pm)[block, block] == (-1)**(v//2)*(I-Q-b)/16
        if b == I-Q:
            a = d*pm*d + (eye(8)-d)*pm*(eye(8)-d)
            cols = Matrix.hstack(*a.columnspace())
            g = cols*(cols.T*cols).inv()*cols.T
            assert g*pm == pm and g*pp == zeros(8) and d*g == g*d
    y = 2*P-Q
    m = y.trace()/2
    t = symbols('t', real=True)
    h = I+t*(y-m*I)
    val = (y*h*h).trace()/(h*h).trace()
    assert simplify(val.diff(t).subs(t, 0)) == norm2(y-m*I)


def derivative_bound():
    for k in (2, 11, 1000):
        f = diag(1, k**6)
        for j in range(7):
            term = diag(1, k**(6-j))*Q*diag(1, k**j)
            assert norm2(term-f*Q) <= norm2(f*Q-Q*f)


def normalization():
    # Invertible noncommuting square roots, exact common Schmidt basis.
    den = sqrt(85**2+104**2)
    s = diag(85, 104)/den
    g = [Matrix([[75, c], [c, 96]])/den for c in (40, -40)]
    assert norm2(s) == 1 and all(a.det() > 0 for a in g)
    assert sum((a**2 for a in g), zeros(2)) == 2*s*s
    assert g[0]*g[1] != g[1]*g[0]
    rr = [g[1-i]/sqrt(2) for i in BITS]
    p = [[I-P, P], [I-Q, Q]]
    q = [[I-Q, Q], [P, I-P]]
    a = {(i, x): s.inv()*rr[i]*p[i][x]*rr[i]*s.inv()
         for i, x in product(BITS, repeat=2)}
    b = {(j, y): s.inv()*g[j]*q[j][y]*g[j]*s.inv()/2
         for j, y in product(BITS, repeat=2)}
    assert sum(a.values(), zeros(2)) == sum(b.values(), zeros(2)) == I
    mass = 0
    forbidden = 0
    corrected = 0
    for i, x, j, y in product(BITS, repeat=4):
        prob = (a[i, x]*s*b[j, y]*s).trace()
        assert 2*prob == (a[i, x]*g[j]*q[j][y]*g[j]).trace()
        after = norm2(p[i][x]*rr[i]*q[j][y])
        assert after == (a[i, x]*s*q[j][y]*s).trace()
        mass += prob
        if i == j and x != y:
            forbidden += prob
            corrected += after
    assert mass == 1
    assert corrected <= 4*forbidden+2*sum(norm2(u-s) for u in g)
    for i, x in product(BITS, repeat=2):
        h = p[i][x]*rr[i]-rr[i]*q[i][x]
        assert norm2(h) <= corrected
        assert norm2(rr[i]*q[i][x]-q[i][x]*rr[i]) <= 2*norm2(h)


def ideal_payment():
    # The two yes events resolve the identity. Forbidden pairs are losses.
    coeff = [1, 3]
    cell = [[I-Q, Q], [Q, I-Q]]
    w = [1+Rational(c, 8) for c in coeff]
    z = sum(w)
    a = {(i, x): w[x]*cell[i][x]/z for i, x in product(BITS, repeat=2)}
    assert sum(a.values(), zeros(2)) == I
    d = {}
    pay = 0
    for i, x, j, y in product(BITS, repeat=4):
        forbidden = (i == j) != (x == y)
        m = 16*w[x]/(2 if forbidden else 1)
        assert m.is_integer
        d[i, x, j, y] = int(m)
        prob = (a[i, x]*cell[j][y]).trace()/4
        if forbidden:
            assert prob == 0
        pay += prob*log(m)
    h1 = -sum((v/z)*log(v/z) for v in w)
    assert simplify(h1+log(2)+pay-log(16*2*z)) == 0
    k = lcm(*d.values())
    for m in d.values():
        assert all(len(range(v, k, m))*m == k for v in range(m))
    for h in (3, 8, 16):
        target_power = Rational(11, 7)
        ell = int(2**h*target_power)
        height = 2**h*(2**h*target_power/ell-1)
        assert 0 <= height < 1
        assert ell*(1+height*Rational(1, 2**h)) == 2**h*target_power


if __name__ == '__main__':
    cells()
    derivative_bound()
    normalization()
    ideal_payment()
    print('arbitrary-sum: exact checks passed')
