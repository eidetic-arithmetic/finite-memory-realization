#!/usr/bin/env python3
"""Exact small-matrix checks for sum-capacity.tex. Uses SymPy."""
from itertools import product

from sympy import Matrix, Rational as R, diag, eye, kronecker_product, simplify, sqrt
from sympy import symbols, zeros

BITS = (0, 1)
I = eye(2)
P = diag(1, 0)
X = Matrix([[0, 1], [1, 0]])
Z = diag(1, -1)


def norm2(a):
    return simplify((a.H * a).trace())


def tau(a):
    return (a[0, 0] + a[1, 1]) / 2


def twosided_score():
    # Two yes projections, one row P_0+P_1=I and one conflict.
    k = 4

    def score(c, d):
        return (sum(tau(a+b-a*b) for a, b in zip(c, d))
                - k*tau((c[0]+c[1]-I)*(d[0]+d[1]-I))
                - k*tau(c[0]*d[1]+c[1]*d[0])/2)

    t = symbols('t', real=True)
    p = [P, I-P]
    c = [(I+t*h)*q*(I+t*h) for q, h in zip(p, [Z+X, 2*X-Z])]
    d = [(I+t*h)*q*(I+t*h) for q, h in zip(p, [3*X, Z])]
    assert score(c, d).subs(t, 0) == 1
    assert score(c, d).diff(t).subs(t, 0) == 0
    assert sum(tau(a) for a in c).diff(t).subs(t, 0) != 0

    def coefficient(i, j, a, b):
        return (R(a+b, 2) - int(i == j)*a*b
                - k*(a-R(1, 2))*(b-R(1, 2)) - R(k, 2)*int(i != j)*a*b)

    # Noncommuting off-axis measurements with normalized average labels.
    w = Matrix([[3, -4], [4, 3]]) / 5
    tables = []
    for u, v in [(12, 5), (4, 3)]:
        den = sqrt(u*u+v*v)
        effects = {}
        for i in BITS:
            root = (u*I+(-1)**i*v*X)/den
            effects[i, 1] = root*w*p[i]*w.T*root
            effects[i, 0] = root**2-effects[i, 1]
        assert sum(effects.values(), zeros(2)) == 2*I
        tables.append(effects)
    ca, db = tables
    total = sum(coefficient(i, j, a, b)*tau(ca[i, a]*db[j, b])
                for i, j, a, b in product(BITS, repeat=4))
    assert total == score([ca[i, 1] for i in BITS], [db[j, 1] for j in BITS])

    # Deterministic graph with both marginal means uniform on every type.
    copies, scale, base = 32, R(1, 16), 4
    erased = 0
    for i, j, a, b in product(BITS, repeat=4):
        h = base-coefficient(i, j, a, b)
        degree = copies*scale*h
        assert degree.is_integer and 0 < degree <= copies
        edges = [(u, v) for u, v in product(range(copies), repeat=2)
                 if (u+v) % copies < degree]
        assert len(edges) == copies*degree
        for side in BITS:
            assert all(sum(pair[side] == x for pair in edges) == degree
                       for x in range(copies))
        assert sum(t*u+v for u, v in edges) == degree*(t+1)*sum(range(copies))
        erased += (copies**2 if i == j and a != b else len(edges))*tau(
            p[i]*p[j] if a and b else
            (p[i] if a else I-p[i])*(p[j] if b else I-p[j]))
    assert 1-erased/(4*copies**2) == 1-scale*base+scale/4


def regular_base():
    n, r = 4, 8
    levels = (8, 2, 6, 5)
    labels = list(product(range(n), range(r)))
    def wins(x, z):
        i, u = x
        j, v = z
        return int((u+v) % r < levels[i^j])
    for x in labels:
        assert sum(wins(x, z) for z in labels) == sum(levels)
        assert all(wins(x, z) == wins(z, x) for z in labels)
        assert all(wins(x, (x[0], t)) for t in range(r))
    h = [(-1)**i*(3*Z+4*X)/10 for i in range(n)]
    j = [(-1)**(i//2)*Z/2 for i in range(n)]
    mean = sum(wins(x, z)*tau(h[x[0]]*j[z[0]]) for x in labels for z in labels)
    assert abs(mean) <= len(labels)**2*R(1, 8)


def clipping():
    w = Matrix([[3, -4], [4, 3]]) / 5
    root = diag(13, 2)
    for e in (P, I-P):
        c = root*w*e*w.T*root
        # Z=10, clipping off the first coordinate.
        assert c[0, 1]**2 <= c[0, 0]*10
        assert sqrt(c[0, 0]**2+4*c[0, 1]**2) <= 3*13**2


def tilting():
    # Biased two-label test. Both isometry ranges are spanned by plus.
    t = symbols('t', real=True)
    v = Matrix([1, 1])/sqrt(2)
    psi = kronecker_product(v, v)
    w = diag(1, 1, 1, 0)
    p = R(3, 4)
    u = (eye(4)+t*(w-p*eye(4)))*psi
    assert norm2(u) == 1+t*t*p*(1-p)
    assert (norm2(w*u)/norm2(u)).diff(t).subs(t, 0) == 2*p*(1-p)
    for a in [kronecker_product(I-v*v.T, I), kronecker_product(I, I-v*v.T)]:
        assert simplify(norm2(a*u)/t**2) <= p*(1-p)


def spectral_terms():
    # Nondiagonal square roots with sharply separated Schmidt coefficients.
    for k in (32, 256):
        s = diag(k*k-1, 2*k)/(k*k+1)
        assert norm2(s) == 1
        roots = []
        for sign in (1, -1):
            v = s*(I+sign*R(3, 5)*X)*s
            root = (v+sqrt(v.det())*I)/sqrt(v.trace()+2*sqrt(v.det()))
            assert (root**2-v).applyfunc(simplify) == zeros(2)
            roots.append(root)
        assert sum((v*v for v in roots), zeros(2)).applyfunc(simplify) == 2*s*s
        mass = 0
        for u in roots:
            h = u-s
            far = P*h*(I-P)
            assert simplify(sum(norm2(far*s.inv()*v) for v in roots)
                            - 2*norm2(far)) == 0
            for v in roots:
                j = v-s
                t = u*s.inv()*v
                parts = h+j+(h-far)*s.inv()*j+far*s.inv()*v-far
                assert (t-s-parts).applyfunc(simplify) == zeros(2)
                mass += norm2(t)
        assert simplify(mass) == 4
        f = (I+X)/2
        a = P*s*f+(I-P)*s*(I-f)
        q = norm2(a)
        assert 0 < q < 1 and norm2(a-q*s) == q*(1-q)


if __name__ == '__main__':
    twosided_score()
    regular_base()
    clipping()
    tilting()
    spectral_terms()
    print('sum-capacity: all exact checks passed')
