"""Finite identities in the proof of the paired relative entropy inequality."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial, prod


def partitions(n, b, upper=None):
    if b == 0:
        if n == 0:
            yield ()
        return
    for i in range(min(n, n if upper is None else upper), -1, -1):
        for tail in partitions(n-i, b-1, i):
            yield (i,)+tail


def dims(lam):
    b = len(lam)
    pairs = [(i, j) for i in range(b) for j in range(i+1, b)]
    top = prod(lam[i]-lam[j]+j-i for i, j in pairs)
    u = F(top, prod(j-i for i, j in pairs))
    v = F(factorial(sum(lam))*top, prod(factorial(a+b-i-1) for i, a in enumerate(lam)))
    assert u.denominator == v.denominator == 1
    return int(u), int(v)


def schur():
    count = twists = 0
    for b in range(1, 7):
        for n in range(0, 21):
            mass = 0
            for lam in partitions(n, b):
                u, v = dims(lam)
                count += 1
                mass += u*v
                assert dims(lam+(0,))[1] == v
                if n:
                    previous = [dims(lam[:i]+(t-1,)+lam[i+1:])[1]
                                for i, t in enumerate(lam)
                                if t > (lam[i+1] if i+1 < b else 0)]
                    assert sum(previous) == v
                for q in range(1, min(lam)+1):
                    mu = tuple(t-q for t in lam)
                    u0, v0 = dims((q,)*b)
                    u1, v1 = dims(mu)
                    assert u0 == 1 and u1 == u and v0*v1 <= v
                    twists += 1
            assert mass == b**n
    print("Schur dimensions and determinant twists:", count, twists)


def cheb(k, x):
    a, b = F(1), x
    for _ in range(k):
        a, b = b, 2*x*b-a
    return a


def filters():
    count = 0
    for m in range(2, 33):
        for k in (1, 3, 7, 15, 31):
            a = cheb(k, F(m+1, m-1))
            assert a > 1
            for j in range(m+1):
                c = cheb(k, F(m+1-2*j, m-1))/a
                if not j:
                    assert c == 1
                else:
                    assert abs(c) <= 1/a
                count += 1
    print("Rational Chebyshev evaluations:", count)


def twirl():
    # Two qubits considered as one four-dimensional tensor, with two copies.
    # Order the copies by (ab),(cd), take P spanned by two Bell vectors.
    # The rectangular specht factor (1,1) has dimension one. Verify the
    # exact normalized component after projecting into the two antisymmetric
    # sectors, including the determinant vector and conjugate label.
    e0 = [1, 0, 0, 1]
    e1 = [0, 1, 1, 0]
    v = [e0[i]*e1[j]-e1[i]*e0[j] for i, j in product(range(4), repeat=2)]
    assert sum(a*a for a in v) == 8
    P = [[F(a*c+b*d, 2) for c, d in zip(e0, e1)] for a, b in zip(e0, e1)]
    for i, j, k, l in product(range(4), repeat=4):
        # P⊗P times (I-swap)/2
        assert (P[i][k]*P[j][l]-P[i][l]*P[j][k])/2 == F(v[4*i+j]*v[4*k+l], 8)
    # The projector on this line sees the twirled normalized Bell state.
    overlap = F(sum(a*a for a in v), 8*4)
    flip = F(sum(v[4*i+j]*v[4*j+i] for i, j in product(range(4), repeat=2)), 8*4)
    assert (overlap**2+flip**2)/2 == F(1, 16)
    print("Rank-one wedge, 256 projector entries and twirled Bell weight 1/16")


def pinching():
    # sigma_i are squares of diagonal matrices with rational entries.
    # A tensor power in two laboratories, diagonal powers allow exact
    # evaluation of squared norms without taking fourth roots.
    s = [F(3, 5), F(4, 5)]
    t = [F(5, 13), F(12, 13)]
    WW = [[(i*i+3*j+i*j+1) % 13 - 6 for j in range(3)] for i in range(4)]
    Y = [[sum(x*y for x, y in zip(a, b)) for b in WW] for a in WW]
    q = [x*y for x in s for y in t]
    full = sum(q[i]*q[j]*Y[i][j]**2 for i, j in product(range(4), repeat=2))
    for n in range(1, 5):
        hist = Counter()
        all_sq = {}
        ids = list(product(range(4), repeat=n))
        for x in ids:
            key = sum(i//2 for i in x), sum(i%2 for i in x)
            weights = prod(q[i] for i in x)
            hist[key] += 1
            all_sq.setdefault(key, [weights, 0])
            assert all_sq[key][0] == weights
            for y in ids:
                if (sum(j//2 for j in y), sum(j%2 for j in y)) == key:
                    all_sq[key][1] += prod(Y[i][j]**2 for i, j in zip(x, y))
        b = (n+1)**2
        assert len(hist) == b
        assert sum(hist[k]*w*w for k, (w, _) in all_sq.items()) == 1
        rhs = sum(w*w*r for w, r in all_sq.values())
        cap = max(F(r, hist[k]) for k, (_, r) in all_sq.items())
        assert full**n <= b*b*rhs <= b**3*cap
    print("Four exact pinching bounds for a nondiagonal positive test")


if __name__ == "__main__":
    schur()
    filters()
    twirl()
    pinching()
