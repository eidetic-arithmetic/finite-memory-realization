"""Exact algebra checks for response.tex, using SymPy rational matrices."""

from itertools import product

from sympy import Matrix, Rational as Q, diag, eye, kronecker_product as kron


def norm2(x):
    return (x.H*x).trace()


def clipping():
    x = Matrix([1, 2, 3])
    y = Matrix([2, -1, 3])

    def reflection(v):
        return eye(3)-2*v*v.T/v.dot(v)

    def test(v, spectrum):
        u = reflection(v)
        p = tuple(min(1, max(-1, a)) for a in spectrum)
        original = u*diag(*spectrum)*u.T
        clipped = u*diag(*p)*u.T
        return original, original-clipped

    r = diag(1, 2, 5)
    cases = ((Q(7, 4), -2, 1), (-1, 1, Q(3, 5)),
             (3, Q(-3, 2), -1), (Q(-8, 7), Q(7, 6), 0))
    for a, b in product(cases, repeat=2):
        d0, d = test(x, a)
        e0, e = test(y, b)
        assert norm2(d*r*e)**2 <= norm2(d.H*d*r)*norm2(r*e*e.H)
        for f, g in ((d0, d), (e0, e)):
            for s in (0, Q(1, 3), Q(3, 4), 1):
                error = norm2((f*f-s**2*eye(3))*r)
                assert norm2(g*r) <= error
                assert norm2(g.H*g*r) <= error
    print("16 noncommuting-basis clipping and sandwich cases checked.")


def terminal():
    z = diag(1, -1)
    x = Matrix([[0, 1], [1, 0]])
    p = kron(z, z)
    e, f = kron(x, eye(2)), kron(z, x)
    j, k = kron(z*x, eye(2)), kron(z, z*x)
    points = [(Q(4, 5), Q(3, 5)), (Q(12, 13), Q(5, 13)),
              (Q(24, 25), Q(7, 25))]
    for (b, s), lam in product(points, [0, Q(1, 40), Q(-1, 50)]):
        rho = kron(diag(1+lam, 1-lam), diag(4, 1))/10
        b1 = b*e+s*f
        db1 = lam*b*j+Q(3, 5)*s*k
        word = k*b1
        star = (e-b*b1)/s
        dstar = -b*db1/s
        err = lam*j/s
        assert star == s*e-b*f
        assert rho*star-star*rho == rho*(dstar+err)+(dstar+err)*rho
        assert word*star == star*word

        def trace(q):
            return (rho*p*q).trace()

        def central(d):
            return trace(d*star*word)+trace(word*d*star)

        assert central(k) == 0
        assert 2*trace(word) == central(dstar)+central(err) == 2*lam*s
    print("9 terminal cancellations with exact and perturbed central ratios checked.")


if __name__ == "__main__":
    clipping()
    terminal()
