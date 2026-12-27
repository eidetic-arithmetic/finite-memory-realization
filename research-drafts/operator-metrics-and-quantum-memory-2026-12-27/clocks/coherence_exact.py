"""Exact checks for coherence.tex. Every matrix entry is rational."""

from sympy import Matrix, Rational as Q, diag, eye, zeros


def factor(roots):
    d = len(roots)
    r = diag(*roots)
    p = r*r
    assert p.trace() == 1
    b = Matrix(d, d, lambda i, j: i+j+1 if i != j else 0)
    n = Matrix(d, d, lambda i, j: b[i,j]*roots[j]/(p[i,i]+p[j,j]))
    assert n*r+r*n.T == b
    assert (n*n.T).trace() == sum(
        b[i,j]**2/(p[i,i]+p[j,j]) for i in range(d) for j in range(i))
    print("Ensemble derivative and coefficient verified at", roots)


def gram(roots):
    d = len(roots)
    x = Matrix([i+1 for i in range(d)])
    u = eye(d)-2*x*x.T/(x.T*x)[0]
    assert u.T*u == eye(d)
    r = diag(*roots)
    s = diag(*reversed(roots))
    m = r.row_join(u*s)
    g = m.T*m
    off = r*u*s
    block = diag(r*r, s*s)
    assert g-block == zeros(d).row_join(off).col_join(off.T.row_join(zeros(d)))
    for t in (Q(1,17), Q(1,5), Q(2,3)):
        a = r*r+t*eye(d)
        b = s*s+t*eye(d)
        assert (g+t*eye(2*d)).det() == t**d*(m*m.T+t*eye(d)).det()
        assert ((g+t*eye(2*d)).det()/(a.det()*b.det()) ==
                (eye(d)-b.inv()*off.T*a.inv()*off).det())
    print("Gram and Schur determinant verified at", roots)


def pinch(c):
    d, e = c.shape
    for i in range(1, d):
        for j in range(1, e):
            r = diag(*([1]*i+[-1]*(d-i)))
            s = diag(*([1]*j+[-1]*(e-j)))
            kept = (c-r*c*s)/2
            hi = c[:i, j:]
            lo = c[i:, :j]
            assert kept*kept.T == diag(hi*hi.T, lo*lo.T)
            for k in (1,2,3,5):
                lhs = ((c*c.T)**k).trace()
                mid = ((kept*kept.T)**k).trace()
                rhs = sum(a**k for a in (hi*hi.T).diagonal())
                rhs += sum(a**k for a in (lo.T*lo).diagonal())
                assert lhs >= mid >= rhs
    print("All row/column cuts and four Schatten powers verified for", c.shape)


if __name__ == "__main__":
    for roots in ([Q(3,5),Q(4,5)], [Q(2,7),Q(3,7),Q(6,7)]):
        factor(roots)
        gram(roots)
    pinch(Matrix([[2,-1,3], [4,1,7], [-1,2,1]])/7)
    pinch(Matrix(4,5,lambda i,j: Q((2*i+j*j)%7-3, 10+i+j)))
