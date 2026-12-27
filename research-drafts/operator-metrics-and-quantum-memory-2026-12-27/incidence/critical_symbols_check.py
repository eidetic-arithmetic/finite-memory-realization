#!/usr/bin/env python3
"""Exact jet, reality, modulation and cost checks for critical-symbols.tex."""
from sympy import I, Matrix, Rational, diag, eye, factorial, simplify, sqrt, symbols, zeros

z = symbols("z", nonzero=True)


def adjoint(a):
    return a.T.subs({I: -I, z: 1/z}, simultaneous=True)


def reduce_matrix(a):
    return a.applyfunc(lambda x: x.expand().cancel())


def jets(poly, at, n):
    return [simplify(poly.diff(z, j).subs(z, at)/factorial(j)) for j in range(n)]


def inverse_weight_orders():
    # z = exp(-i theta). Coincident dispersions and nonconstant polarization.
    f = I*(z-1/z)
    w = z+1/z
    levels = diag(f, f**5, f*w**3, f*w**2)
    block = Matrix([[1,1],[z,-z]])/sqrt(2)
    u = diag(block, block)
    assert reduce_matrix(adjoint(u)*u) == eye(4)
    symbol = u*levels*adjoint(u)
    assert reduce_matrix(symbol-adjoint(symbol)) == zeros(4)
    skew = reduce_matrix(-I*symbol)
    assert reduce_matrix(skew+skew.T.subs(z, 1/z)) == zeros(4)
    assert all(not term.has(I) for term in skew)
    expected = {1:[1,5,1,1], -1:[1,5,1,1], I:[0,0,3,2], -I:[0,0,3,2]}
    terms = []
    for node in expected:
        orders = [next(k for k,x in enumerate(jets(levels[j,j],node,6)) if x != 0)
                  for j in range(4)]
        assert orders == expected[node]
        terms.extend(t for t in orders if t % 2)
    # A fixed polarization leaks into the order-five branch. Interpolate jets instead.
    q = 3
    g = ((z+1)*(z*z+1)/4)**q
    corrector = sum(c*(z-1)**i for i,c in enumerate(jets(1/g,1,q)))
    b = g*corrector*u[:,0]
    coeff = reduce_matrix(adjoint(u)*b)
    for node in expected:
        for j in range(4):
            want = [int(node==1 and j==0),0,0]
            assert jets(coeff[j], node, q) == want
    unc = reduce_matrix(adjoint(u)*u[:,0].subs(z,1))
    assert jets(unc[1],1,2) == [0,Rational(1,2)]
    assert 2*1-5 < -1
    print("node orders and polarization leakage checked")
    return sum(Rational(1,48*(ord0+1)) for ord0 in terms)


def real_channels():
    p = Matrix([[1, -I],[1,I]])/sqrt(2)
    assert p.H*p == eye(2)
    u, v = symbols("u v", real=True)
    test = Matrix([[I*u,v],[-v,-I*u]])
    for a in range(2):
        for b in range(2):
            assert sum((p[i,a].conjugate()*p[i,b]*test for i in range(2)),
                       zeros(2)) == int(a==b)*test
    print("real channels preserve full multiplicity")


def rates(A):
    assert A == Rational(1,48)*(3+Rational(2,6)+Rational(2,4))
    a = 1/(1+1/sqrt(A))
    assert simplify(A*(1/a-1)**2) == 1
    assert simplify(2*A/a-(2*A+2*sqrt(A))) == 0
    B = Rational(1,48)
    assert simplify(1/(2*B+2*sqrt(B))-24/(1+sqrt(48))) == 0
    print("mixed-order coefficient", A, "and threshold identity")


if __name__ == "__main__":
    a0 = inverse_weight_orders()
    real_channels()
    rates(a0)
