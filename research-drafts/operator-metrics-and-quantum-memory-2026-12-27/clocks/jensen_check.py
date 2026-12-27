"""Exact rational and floating-point checks of jensen.tex."""

import numpy as np
import sympy as sp
from sympy import Rational as Q, Matrix, diag, eye, kronecker_product as kron


def exact():
    # Noncommuting positive pairs of known spectra.
    u = Matrix([[3, -4], [4, 3]])/5
    for s in (2, 4, 7):
        a = diag(s, 1)/(s+8)
        b = u*diag(4, 3)*u.T/(s+8)
        r = a+b
        v = (a-b).vec()
        for x in (Q(1, 8), Q(2, 7), Q(5, 6), Q(12, 13)):
            h = ((1+x)*kron(eye(2), r)+(1-x)*kron(r.T, eye(2)))/2
            c = ((1+x)*kron(eye(2), a-b)-(1-x)*kron((a-b).T, eye(2)))/2
            p = 1+x*x*(v.T*((h+c).inv()+(h-c).inv())*v)[0]/2
            y = 1-x*x*(v.T*h.inv()*v)[0]
            value = sum((z+w)*u[i, j]**2 /
                        (1-x*x*Q(z-w, z+w)**2)/(s+8)
                        for i, z in enumerate((s, 1))
                        for j, w in enumerate((4, 3)))
            assert p == value
            assert y*p >= 1
    print("12 exact pencil inverses and complementary product inequalities.")


def dual():
    poles = (Q(1, 4), Q(1, 3), Q(5, 6))
    x = sp.Symbol("x")
    for extra in ((), (0,), (1,), (0, 1)):
        v = tuple(sorted(poles+extra))
        m = len(v)
        g = sp.cancel(sum(Q(2*j+2, m*(m+1))/(x-t) for j, t in enumerate(v)))
        ghat = sp.cancel(1/(x*(x-1)*g))
        h, _ = map(lambda p: sp.Poly(p, x), sp.fraction(g))
        assert h.degree() == m-1
        assert all(h(a)*h(b) < 0 for a, b in zip(v, v[1:]))
        w0 = sp.cancel(x*ghat).subs(x, 0)
        assert w0 >= 0
        assert w0*h(0)*(-1)**(m-1)/h.LC() == sp.prod(v)
        assert sp.cancel(1/(x*(x-1)*ghat)-g) == 0
    print("4 exact reciprocal laws including every endpoint pattern.")


def entropy():
    def spectral(x, f):
        w, u = np.linalg.eigh(x)
        return (u*f(w))@u.T

    def logtrace(x):
        u = np.linalg.eigvalsh(x)
        return np.sum(u*np.log(u))

    rng = np.random.default_rng(39)
    grid, weights = np.polynomial.legendre.leggauss(96)
    worst = 0
    for size in (2, 3):
        for _ in range(5):
            x, y = rng.normal(size=(2, size, size))
            i = np.eye(size)
            a, b = (z.T@z+i for z in (x, y))
            a, b = a/np.trace(a+b), b/np.trace(a+b)
            r, d = a+b, a-b
            gain = np.log(2)+logtrace(a)+logtrace(b)-logtrace(r)
            computed = 0
            for node, weight in zip(grid, weights):
                s = (node+1)/2
                h = ((1+s)*np.kron(i, r)+(1-s)*np.kron(r.T, i))/2
                c = ((1+s)*np.kron(i, d)-(1-s)*np.kron(d.T, i))/2
                root = spectral(h, np.sqrt)
                inv = np.linalg.inv(root)
                k = inv@c@inv
                ev, basis = np.linalg.eigh(k)
                probs = (basis.T@root@i.ravel())**2
                computed -= weight*(probs@np.log1p(-ev**2))/(4*s*s)
            worst = max(worst, abs(gain-computed))
    assert worst < 1e-9
    print("10 entropy integrals checked. Largest error", worst)


if __name__ == "__main__":
    exact()
    dual()
    entropy()
