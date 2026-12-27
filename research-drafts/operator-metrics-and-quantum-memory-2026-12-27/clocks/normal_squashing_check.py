"""Rational checks of normal-squashing.tex, including the extra parity bit."""

from itertools import product
from sympy import Matrix, Rational as Q, diag, eye, kronecker_product as kron, zeros


def parity():
    roots = [Q(1,3), Q(2,3), Q(2,3)]
    probs = [(Q(4,5), Q(3,5)), (Q(12,13), Q(5,13)), (Q(24,25), Q(7,25))]
    t = sum(2*r*r*x*y for r, (x,y) in zip(roots, probs))
    for spectator in ((Q(4,5), Q(3,5)), (0,1), (1,0)):
        i = eye(2)
        x = Matrix([[0, 1], [1, 0]])
        z = diag(1, -1)
        sq = kron(*(diag(a,b) for a,b in probs+[spectator]))
        r = sq*sq
        p = kron(z,z,z,z)
        w = sum((roots[j]*kron(*([z]*j+[x]+[i]*(3-j))) for j in range(3)),
                zeros(16))
        assert p*w == -w*p and p*r == r*p and w*w == eye(16)
        bias = 1
        for a,b in probs+[spectator]:
            bias *= a*a-b*b
        assert (p*r).trace() == bias
        word = eye(16)
        for j, (a,b) in enumerate(probs):
            c = a*a-b*b
            left = kron(*([z]*j+[x]+[i]*(3-j)))
            # Real matrix below is -i D_j in the parity recurrence.
            signed = kron(*([z]*j+[z*x]+[i]*(3-j)))
            assert r*left-left*r == c*(r*signed+signed*r)
            h = signed*left
            assert h*h == eye(16)
            assert (r*p*word).trace() == c*(r*p*word*h).trace()
            word = word*h
        pos = [j for j in range(16) if p[j,j] == 1]
        neg = [j for j in range(16) if p[j,j] == -1]
        u = w.extract(pos, neg)
        s0 = sq.extract(pos, pos)
        s1 = u * sq.extract(neg, neg) * u.T
        a, b = s0*s0, s1*s1
        assert 2*a.trace() == 1+bias
        assert 2*b.trace() == 1-bias
        assert 2*(s0*s1).trace() == t
        v = eye(16).extract(pos, list(range(16)))
        q = v.col_join(v*w)
        assert q*q.T == eye(16)
        assert q*r*q.T == diag(a, b)
        assert q*(r+w*r*w)*q.T == diag(a+b, a+b)
    print("Three parity splits verified at coherence", t)


def count(n):
    dp = [1]+[0]*n
    for j in range(1,n+1):
        for k in reversed(range(j,n+1)):
            dp[k] += dp[k-j]
    count = sum(1 for bits in product(range(2), repeat=n)
                if sum((i+1)*b for i,b in enumerate(bits)) <= n)
    assert count == sum(dp)
    print("Occupation cutoff", n, "contains", count, "basis states.")


if __name__ == "__main__":
    parity()
    for n in [4, 9, 15]:
        count(n)
