"""Exact algebra checks for onset.tex, using SymPy rational matrices."""

from sympy import Matrix, Rational as Q, diag, eye, kronecker_product as kron


def ordered():
    # A two-copy example evaluated at integral is via matrix powers.
    v = Matrix([[0, 1], [1, 0]])
    p = diag(1, -1)
    w = (kron(v, eye(2))+kron(p, v))/2**Q(1, 2)
    u = (kron(v, eye(2))-kron(p, v))/2**Q(1, 2)
    assert w*w == u*u == eye(4)
    assert u*w == -w*u
    for beta in (2, 3, 5):
        a = kron(diag(beta, 1), diag(beta, 1))
        b = (a+w*a*w)/2
        a0 = (a+u*a*u)/2
        b0 = (b+u*b*u)/2
        assert b0 == (a0+w*a0*w)/2
        for k in (-2, -1, 1, 2):
            x, y = b**k*a**(-k), b0**k*a0**(-k)
            m = a**k*w*a**(-k)
            n = a0**k*w*a0**(-k)
            mp = a**(-k)*u*a**k
            np = b**(-k)*u*b**k
            split = ((m-n)*u+a**k*(mp-np)*w*a**(-k)
                     +y.inv()*w*u*y-x.inv()*w*u*x)
            assert m*u+u*m == split
    print("12 ordered dephasing identities checked.")


def unitary():
    z = diag(1, -1)
    s = Matrix([[0, 1], [0, 0]])
    for h in (Q(1, 2), Q(2, 3), Q(3, 4)):
        r = [h**(2*j+1) for j in range(3)]
        g = kron(*(diag(1, x) for x in r))
        rho = g*g/(g*g).trace()
        w = kron(z, z, z)

        def tau(m):
            return (rho*m).trace()

        for j, q in enumerate(r):
            ann = kron(*([z]*j+[s]+[eye(2)]*(2-j)))
            n = ann.T*ann
            m = ann*ann.T
            assert n+m == eye(8)
            assert ann*g == q*g*ann
            assert w*ann.T == -ann.T*w
            assert tau(w*n) == q*q*tau(ann*w*ann.T) == -q*q*tau(w*m)
            phase = eye(8)-2*n
            old = tau(w)
            w = w*phase
            assert old == (1-q*q)/(1+q*q)*tau(w)
        assert w == eye(8)
    print("9 exact unitary phase steps checked.")


if __name__ == "__main__":
    ordered()
    unitary()
