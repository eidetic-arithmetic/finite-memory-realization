"""Exact rational matrix checks for majorana.tex.

Use V on 3 distinguished pairs of eigenvectors. The model with identical
spectral measure is a linear combination of three Majorana operators.
No floating point arithmetic is used.
"""

from functools import reduce
from itertools import product
from operator import mul

from sympy import Matrix, Rational as Q, diag, eye, kronecker_product, zeros


def kron(*factors):
    return kronecker_product(*factors)


def conj_by(t, a):
    return t*a*t


def expected(r, *ops):
    return (r*reduce(mul, ops, eye(r.rows))).trace()


def shifted(r, v, k):
    return r**k * v * r**(-k)


def relative(r, m, k):
    return (r**(1-k) * m**k).trace()


def check_relative(r, v, norm):
    # Reflection v / sqrt(norm), with density matrix r diagonal.
    m = (r + v*r*v/norm)/2
    assert m.trace() == r.trace() == 1
    assert v*v == norm*eye(v.rows)
    assert (r*r*m.inv()).trace() <= 2
    for k in range(1, 5):
        factors = []
        for j in reversed(range(k)):
            pair = shifted(r, v, -1-j) * shifted(r, v, -j) / norm
            factors.append((eye(r.rows) + pair)/2)
        assert expected(r, *factors) == relative(r, m, k)


def check_mixing(r, v, p):
    n = r.rows
    a, b = kron(v, eye(n)), kron(p, v)
    assert a*b+b*a == zeros(n*n)
    w = a+b
    z = a-b
    assert w*w == z*z == 2*eye(n*n)
    assert w*z+z*w == zeros(n*n)
    r2 = kron(r, r)
    m = (r + conj_by(v, r))/2
    y = (r2 + conj_by(w, r2)/2)/2
    y = (y + conj_by(z, y)/2)/2
    assert y == kron(m, m)
    check_relative(r2, w, 2)
    return r2, w


def wick(obs, r):
    if not obs:
        return 1
    return sum((-1)**(j+1)*expected(r, obs[0], obs[j])
               * wick(obs[1:j]+obs[j+1:], r)
               for j in range(1, len(obs)))


def check_pairings(r, v, r2, w, target, gamma):
    for shifts in [(0, 0), (-1, 0), (2, -1, 0, 1), (-2, 1, 3, -1),
                   (-1, -3, 1, 0, -1, 2)]:
        raw = [shifted(r, v, k) for k in shifts]
        model = [shifted(target, gamma, k) for k in shifts]
        mixed = [shifted(r2, w, k) for k in shifts]
        exact = expected(target, *model)
        assert exact == wick(raw, r)
        if len(shifts) == 4:
            # Equal sites have weight 1/2, distinct sites give the
            # Wick contribution with the crossing term subtracted.
            assert expected(r2, *mixed)/4 == (expected(r, *raw) + exact)/2


def check_determinant(roots, cs):
    j = Matrix([[0, 1], [-1, 0]])
    k = diag(*(c*j for c in cs))
    v = Matrix([x for t in roots for x in (t, 0)])
    pr = eye(2*len(cs)) - v*v.T
    small = pr*k*pr
    # Since the skew spectrum is symmetric, square the determinant ratio.
    for y in (Q(1,4), Q(2,3), Q(5,6), Q(17,18)):
        i = eye(k.rows)
        lhs = (i+y*y*small*small).det() / (i+y*y*k*k).det()
        rhs = sum(t*t/(1-y*y*c*c) for t, c in zip(roots, cs))
        assert lhs == rhs*rhs
    for c, s in zip(cs, (Q(4,5), Q(12,13), Q(24,25))):
        assert c*c+s*s == 1


def main():
    roots = (Q(1,3), Q(2,3), Q(2,3))
    cs = (Q(3,5), Q(5,13), Q(7,25))
    i = eye(2)
    x = Matrix([[0, 1], [1, 0]])
    z = diag(1, -1)
    rr = [(i+c*z)/2 for c in cs]
    r = diag(*(t*t*a for t, a in zip(roots, rr)))
    p = diag(z, z, z)
    v = diag(x, x, x)
    assert p*v == -v*p and p*r == r*p
    r2, w = check_mixing(r, v, p)
    target = kron(*rr)
    gamma = sum((roots[j]*kron(*([z]*j+[x]+[i]*(2-j))) for j in range(3)),
                zeros(8))
    check_relative(target, gamma, 1)
    check_pairings(r, v, r2, w, target, gamma)
    check_determinant(roots, cs)
    print("Rational mixing, relative moments through order 4, Wick pairings")
    print("through length 6 and four determinant ratios verified.")


if __name__ == "__main__":
    main()
