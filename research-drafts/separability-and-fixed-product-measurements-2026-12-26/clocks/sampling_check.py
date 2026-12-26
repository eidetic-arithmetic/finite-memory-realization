"""Exact checks for sampling.tex. Standard library only."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def subsets(n, k=None):
    for j in range(n+1) if k is None else [k]:
        for indices in combinations(range(n), j):
            yield sum(1 << i for i in indices)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def outer(x):
    return tuple(tuple(a*b for b in x) for a in x)


def mul(A, B):
    return tuple(tuple(dot(r, c) for c in zip(*B)) for r in A)


def norm2(A):
    return sum(dot(r, r) for r in A)


def lincomb(terms):
    weighted = list(terms)
    n = len(weighted[0][1])
    return tuple(tuple(sum(t*A[i][j] for t, A in weighted)
                       for j in range(n)) for i in range(n))


def fourier(values, n):
    return {s: lincomb((F((-1)**((s & x).bit_count()), 1 << n), A)
                       for x, A in values.items()) for s in range(1 << n)}


def thin(n, law, t):
    """Joint thinning and its derivative t*d/dt for a set and a record."""
    result, derivative = defaultdict(F), defaultdict(F)
    for (s, o), w in law.items():
        for A in subsets(n):
            if A & s != A:
                continue
            a, r = A.bit_count(), (s ^ A).bit_count()
            mass = w*t**a*(1-t)**r
            result[A, o] += mass
            derivative[A, o] += mass*(a-r*t/(1-t))
    assert sum(result.values()) == sum(law.values())
    for (A, o), mass in list(result.items()):
        incoming = sum(result.get((A | 1 << i, o), 0)
                       for i in range(n) if not (A >> i) & 1)
        assert derivative[A, o] == A.bit_count()*mass-incoming
    return result, derivative


def experiment(m):
    n, k = 4, 2
    # Each independent pair of effects consists of complementary
    # rank-one rational projectors. Different pairs need not commute.
    ops = {}
    for j, I in enumerate(subsets(n, k)):
        u, v = (3, 4) if j % 2 else (5, 12)
        for y, w in ((I, (u, v)), (0, (-v, u))):
            ops[I, y] = (outer(w), F(1, comb(n, k)*dot(w, w)))
    assert lincomb((weight, A) for A, weight in ops.values()) == ((1, 0), (0, 1))
    V = {}
    for x in range(1 << n):
        Q = lincomb((weight*(1-F(((x ^ y) & I).bit_count(), k)), A)
                    for (I, y), (A, weight) in ops.items())
        power = ((1, 0), (0, 1))
        for _ in range(m):
            power = mul(power, Q)
        V[x] = power
    coeff = fourier(V, n)
    assert all(s.bit_count() <= m or norm2(A) == 0 for s, A in coeff.items())
    total = sum(norm2(A) for A in coeff.values())
    assert total == sum(norm2(A) for A in V.values()) / (1 << n)
    joint = {}
    exact = defaultdict(F)
    cost = changes = F(0)
    for (I, y), (A, weight) in ops.items():
        # E_o is weight times A. Its square root is proportional to A.
        scale = weight/(A[0][0]+A[1][1])/total
        vals = {x: mul(A, V[x]) for x in V}
        hat = fourier(vals, n)
        for s, a in hat.items():
            joint[s, I, y] = scale*norm2(a)
        for i in range(n):
            if not I & (1 << i):
                continue
            kept = {}
            for x, a in vals.items():
                if (x ^ y) & (1 << i):
                    cost += scale*norm2(a)/(1 << n)
                    kept[x] = ((0, 0), (0, 0))
                else:
                    kept[x] = a
            revised = fourier(kept, n)
            for s, a in revised.items():
                exact[s, i] += scale*norm2(a)
                changes += scale*norm2(lincomb([(1, a), (-1, hat[s])]))
    assert sum(joint.values()) == 1
    assert cost == changes
    assert sum(exact.values()) == k-cost
    measured = defaultdict(F)
    for (s, I, _), w in joint.items():
        measured[s, I] += w
    for t in (F(1, 4), F(1, 2), F(5, 8), F(9, 10)):
        W, dW = thin(n, measured, t)
        mass, derivative = defaultdict(F), defaultdict(F)
        for (A, I), w in W.items():
            mass[A] += w
            derivative[A] += dW[A, I]
        # Check coefficients of every log posterior in t J'(t) using
        # derivative and the telescoping KL expression separately.
        coeffs = defaultdict(F)
        for (A, I), w in W.items():
            for i in range(n):
                if A & (1 << i):
                    coeffs[A, I] += w
                    coeffs[A ^ (1 << i), I] -= w
        assert all(coeffs[A, I] == dW[A, I] for A, I in W)
        assert sum(derivative.values()) == 0
        H, _ = thin(n, exact, t)
        for i in range(n):
            for A in subsets(n):
                if not A & (1 << i):
                    assert t*H[A, i] == (2-t)*H[A | 1 << i, i]


def thresholds():
    # Parameterize sqrt(u) and sqrt(1-u) by rational points on the
    # unit circle, taking q=c^2+1 so sqrt(p)/sqrt(1-p)=c.
    count = 0
    for c, j in product(range(1, 11), range(1, 50)):
        t = F(j, 50)
        x, y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        if y >= c*x:
            continue
        q = c*c+1
        a, b = x+c*y, c*x-y
        assert a*a+b*b == q
        delta = a*a/q
        assert F(1, q) < delta < 1
        assert (c*a-b)**2/q**2 == y*y
        count += 1
    return count


if __name__ == "__main__":
    for power in (1, 2, 3, 5):
        experiment(power)
    print("Four spectral filters, 16 thinning laws and", thresholds(),
          "rational threshold identities.")
