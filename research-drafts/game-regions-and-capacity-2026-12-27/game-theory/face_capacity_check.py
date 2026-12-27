"""Arithmetic diagnostics for face-capacity.tex. No optimizer or SDP is used."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

from sympy import Matrix, eye, kronecker_product as kron, zeros


def projections():
    """Six magic square lines, a coarser measurement, and a singleton."""
    x = Matrix([[0, 1], [1, 0]])
    z = Matrix.diag(1, -1)
    i = eye(2)
    a, b, c, d = kron(x, i), kron(i, x), kron(i, z), kron(z, i)
    rows = [[a, b, a*b], [c, d, c*d], [a*c, b*d, a*c*b*d]]
    lines = rows + list(zip(*rows))
    out = []
    for j, (u, v, w) in enumerate(lines):
        assert u*v == v*u == (-1 if j == 5 else 1)*w
        out.append([(eye(4)+s*u)*(eye(4)+t*v)/4
                    for s, t in product([-1, 1], repeat=2)])
    out += [[(eye(4)+s*a)/2 for s in [-1, 1]], [eye(4)]]
    for p in out:
        assert sum(p, zeros(4)) == eye(4)
        assert all(u.T == u == u*u and u.trace() > 0 for u in p)
    assert a*d != d*a
    return out


def reciprocal_root_upper(n, degree, scale=10**7):
    """Certified upper bound for n^(-1/degree) by integer bisection."""
    lo, hi = 0, scale
    while lo+1 < hi:
        mid = (lo+hi)//2
        if n*mid**degree >= scale**degree:
            hi = mid
        else:
            lo = mid
    assert n*(hi-1)**degree < scale**degree <= n*hi**degree
    return Q(hi, scale)


def support_checks():
    p = projections()
    k = [len(row) for row in p]
    questions = range(len(k))
    weights = [1, 2, 3, 1, 2, 3, 2, 1]
    total = sum(weights)
    mu = [Q(w, total) for w in weights]
    win = [[[[int(a*b != zeros(4)) for b in py] for a in px]
            for py in p] for px in p]
    # All Alice strategies, with each Bob best reply computed exactly.
    best = 0
    count = 0
    for action in product(*(range(n) for n in k)):
        count += 1
        value = sum(weights[y]*max(
            sum(weights[x]*win[x][y][action[x]][b] for x in questions)
            for b in range(k[y])) for y in questions)
        best = max(best, value)
    c = Q(best, total**2)
    rho = sum(mu[x]*mu[y]*Q(sum(map(sum, win[x][y])), k[x]*k[y])
              for x, y in product(questions, repeat=2))
    assert 0 < rho < c < 1  # u=1 by the maximally entangled witness
    assert sum(w*reciprocal_root_upper(n, 4)
               for w, n in zip(mu, k))**4 < rho*c
    bounds = []
    trials = 0
    for row in p:
        for a in row:
            vector = a.columnspace()[0]
            dimensions = []
            frames = []
            for px in p:
                branches = [b*vector for b in px if b*vector != zeros(4, 1)]
                frame = sum((v*v.T/v.dot(v) for v in branches), zeros(4))
                assert frame*frame == frame and frame.trace() == len(branches)
                dimensions.append(len(branches))
                frames.append(frame)
            bounds.append(sum(w*Q(d, n) for w, d, n in zip(mu, dimensions, k)))
            assert sum(w*reciprocal_root_upper(d, 3)
                       for w, d in zip(mu, dimensions))**3 < c
            for r in range(1, 15):
                h = [Q((x*r+3) % 17, 3) for x in questions]
                f = sum((w*t*t*u for w, t, u in zip(mu, h, frames)), zeros(4))
                assert (sum(w*t for w, t in zip(mu, h))**4
                        <= c*Q((f*f).trace())
                        <= c*sum(w*t**4*d for w, t, d in zip(mu, h, dimensions)))
                trials += 1
    assert min(bounds) <= rho
    print(f"{count} strategies, {trials} frame tests, c = {c}, rho = {rho}")
    # Check all three factors of the neighbourhood estimate before Holder.
    samples = 0
    for z in questions:
        for anchor in range(k[z]):
            col = p[z][anchor].columnspace()[0]
            s = [[Q(col.dot(b*col)/col.dot(col)) for b in row] for row in p]
            active = [win[z][y][anchor] for y in questions]
            sizes = [sum(row) for row in active]
            means = [Q(0), Q(0), Q(0)]
            for y, row in enumerate(s):
                for j, mass in enumerate(row):
                    if not mass:
                        continue
                    first = Q(0)
                    for x in questions:
                        both = [a for a in range(k[x])
                                if active[x][a] and win[y][x][j][a]]
                        n = len(both)
                        b = sum(s[x][a] for a in both)
                        assert n and b > 0
                        ratios = [mass/(n*b), Q(n, sizes[x]), b/(mass*sizes[y])]
                        assert ratios[0]*ratios[1]*ratios[2] == Q(1, sizes[x]*sizes[y])
                        first += mu[x]*ratios[0]
                        for t in range(3):
                            means[t] += mu[x]*mu[y]*mass*ratios[t]
                        samples += 1
                    assert first <= c
            assert max(means) <= c
    print(f"{samples} common-neighbour triples")


def compositions(m, v):
    for cuts in combinations(range(1, m), v-1):
        yield tuple(b-a for a, b in zip((0,)+cuts, cuts+(m,)))


def packing_checks():
    trials = 0
    for v in range(2, 9):
        for s in range(1, v):
            faces = tuple(combinations(range(v), s))
            mult = comb(v-1, s-1)
            assert all(sum(i in f for f in faces) == mult for i in range(v))
            for m in range(v, v+5):
                for counts in compositions(m, v):
                    assert sum(sum(counts[i] for i in f) for f in faces) == mult*m
                    trials += 1
            r = Q(s, v)*(1-Q(1, v*v))+Q(1, v*v)
            assert r < 1
            cost = Q(len(faces), mult)/r**3
            assert cost == Q(v, s)/r**3
            assert cost > Q(v**4, 8*s**4)
    # A nonintegral demand. Prove the strict improvement using two upper
    # rational certificates for the reciprocal fourth roots.
    for n in range(1, 40):
        # Subtract one grid step to certify a lower bound for n^(-1/4).
        left = reciprocal_root_upper(n, 4, 10**12) - Q(1, 10**12)
        right = reciprocal_root_upper(n+1, 4, 10**12) - Q(1, 10**12)
        assert ((left+right)/2)**4 > Q(2, 2*n+1)
    print(f"{trials} integer allocations, 39 strict interpolation comparisons")


if __name__ == "__main__":
    support_checks()
    packing_checks()
