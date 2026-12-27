"""Exact checks for the bridge and triangular cancellations of sharp.tex."""

from fractions import Fraction
from itertools import product, accumulate, permutations

from sympy import Matrix, Rational as Q, eye, diag, kronecker_product as kron, zeros


def bridge():
    rotations = 0
    bridges = 0
    for n in range(1, 7):
        total = 0
        average = Fraction(0)
        for walk in product(range(-2, 3), repeat=n):
            gain = 0
            for j in range(n):
                p = walk[j:]+walk[:j]
                s = list(accumulate(p, initial=0))
                gain += max(0, s[-1]-max(s[:-1]))
            assert gain == max(0, sum(walk))
            rotations += 1
            if sum(walk):
                continue
            bridges += 1
            s = list(accumulate(walk, initial=0))
            total += max(s)-min(s)
            average += sum(Fraction(2*max(0, s[j]), j) for j in range(1, n))
        assert total == average
    print(rotations, "cyclic identities and", bridges, "bridge paths checked.")


def tensor():
    points = [(Q(4, 5), Q(3, 5)), (Q(12, 13), Q(5, 13)), (Q(24, 25), Q(7, 25))]
    c = diag(*(a*a-b*b for a, b in points))
    rho = kron(*(diag(a*a, b*b) for a, b in points))
    z = diag(1, -1)
    x = Matrix([[0, 1], [1, 0]])
    parity = kron(z, z, z)
    ident = eye(8)

    def tau(q):
        return (rho*parity*q).trace()

    def op(v, m):
        return sum((v[i]*kron(*([z]*i+[m]+[eye(2)]*(2-i)))
                    for i in range(3)), zeros(8))

    count = 0
    r = Matrix([1, 2, 3])
    v = eye(3)-2*r*r.T/(r.T*r)[0]
    for order in permutations(range(3)):
        partners = []
        words = [ident]
        volume2 = 1
        for j in order:
            b = op(v[:, j], x)
            d = c*v[:, j]
            raw = op(d, z*x)
            assert rho*b-b*rho == rho*raw+raw*rho
            for h in partners:
                d -= h*d.dot(h)/h.dot(h)
            partners.append(d)
            volume2 *= d.dot(d)
            new = op(d, z*x)*b
            assert new.T*new == d.dot(d)*ident
            more = []
            for word in words:
                for h in partners[:-1]:
                    correction = op(h, z*x)*b
                    assert correction*word+word*correction == zeros(8)
                assert 2*tau(word) == tau(new*word)+tau(word*new)
                assert 2*tau(word) == tau(raw*b*word)+tau(word*raw*b)
                more.extend([new*word, word*new])
                count += 1
            words = more
        assert volume2 == c.det()**2 == tau(ident)**2
    print(count, "triangular cancellations and 6 volume identities checked.")


if __name__ == "__main__":
    bridge()
    tensor()
