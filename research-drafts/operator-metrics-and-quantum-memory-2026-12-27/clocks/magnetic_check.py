"""Exact checks of the parity iteration in magnetic.tex."""

from itertools import permutations
from sympy import Matrix, Rational as Q, diag, eye, kronecker_product as kron, zeros


def run():
    i = eye(2)
    z = diag(1, -1)
    x = Matrix([[0, 1], [1, 0]])
    points = [(Q(4, 5), Q(3, 5)), (Q(12, 13), Q(5, 13)), (Q(24, 25), Q(7, 25))]
    c = [a*a-b*b for a, b in points]
    sq = kron(*(diag(a, b) for a, b in points))
    r = sq*sq
    p = kron(z, z, z)

    def tau(a):
        return (r*a).trace()

    def gam(j, v):
        return kron(*([z]*j + [v] + [i]*(2-j)))

    # The exact transport of a normalized pair in one mode.
    for j, (a, b) in enumerate(points):
        u = gam(j, x)
        d = gam(j, z*x)
        ch = 1/(2*a*b)
        sh = c[j]*ch
        assert ch**2-sh**2 == 1
        assert sq.inv()*u*sq == ch*u-sh*d
        assert sq.inv()*d*sq == ch*d-sh*u
        assert (ch*d-sh*u)*(ch*u-sh*d) == d*u

    v = Matrix([1, 2, 3])
    o = eye(3)-2*v*v.T/(v.T*v)[0]
    assert o.T*o == eye(3)
    b = [sum((o[j,k]*gam(k,x) for k in range(3)),zeros(8)) for j in range(3)]
    # Here d_j includes the factor r'_j in the paper.
    d = [sum((o[j,k]*c[k]*gam(k,z*x) for k in range(3)),zeros(8)) for j in range(3)]
    assert d[0]*d[1]+d[1]*d[0] != zeros(8)
    q = [a*u for a,u in zip(d,b)]
    for j in range(3):
        assert r*b[j]-b[j]*r == r*d[j]+d[j]*r
        assert q[j].T*q[j] == sum(o[j,k]**2*c[k]**2 for k in range(3))*eye(8)
        for k in range(3):
            assert b[j]*b[k]+b[k]*b[j] == (2*eye(8) if j == k else zeros(8))
            assert b[j]*d[k]+d[k]*b[j] == zeros(8)
    count = 0
    for order in permutations(range(3)):
        words = [eye(8)]
        for j in order:
            more = []
            for word in words:
                assert 2*tau(p*word) == tau(p*q[j]*word)+tau(p*word*q[j])
                more.extend([word*q[j], q[j]*word])
                count += 1
            words = more
        assert len(words)*tau(p) == sum(tau(p*word) for word in words)
    assert Q(1, 6) > Q(1, 8)  # after scaling time by 2*pi
    assert Q(1, 4)/4 == Q(1,16) and 2/Q(1,8) == 16
    print("Checked 3 modular transports and", count, "trace recurrences.")


if __name__ == "__main__":
    run()
