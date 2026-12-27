"""Exact finite checks for sum-profile.tex, independent of any solver."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod
from random import Random


def multiplicities(rows):
    """The exponential of N times the negative empirical entropy, up to N**N."""
    return prod(k ** k for k in Counter(rows).values())


def dilution():
    rng = Random(173)
    checked = 0
    for q, R in ((2, 7), (3, 11), (2, 144), (3, 256)):
        for _ in range(16):
            n = 12
            # A common conditioning variable, then two arbitrary symbols at
            # each index. Include independent, copied and constant symbols.
            base = [(rng.randrange(2),) for _ in range(n)]
            history = base
            sizes = [q, q+1] * R
            maxima = []
            for j, size in enumerate(sizes):
                mode = rng.randrange(4)
                col = [0 if mode == 0 else row[-1] % size if mode == 1
                       else rng.randrange(size) for row in history]
                new = [row + (c,) for row, c in zip(history, col)]
                # factor is 2^(n * chain deficit)
                factor = Q(size**n * multiplicities(new), multiplicities(history))
                assert 1 <= factor <= size**n
                marginal = [row + (c,) for row, c in zip(base, col)]
                short = Q(size**n * multiplicities(marginal), multiplicities(base))
                assert short <= factor
                if j % 2:
                    maxima[-1] = max(maxima[-1], factor)
                else:
                    maxima.append(factor)
                history = new

            # Direct log-free dilution inequality multiplied by 2 n N R.
            # This holds for any marginal distribution on the R indices.
            for indices in ([rng.randrange(R) for _ in range(11)],
                            [rng.randrange(R)]*4, list(range(R))):
                N = len(indices)
                deficit = Q(R**N * multiplicities(indices), N**N)
                p, r, s = 2*R, n*R, 2*N*(q+1)**2
                g = gcd(p, r, s)
                lhs = prod(maxima[i] for i in indices)**(p//g)
                rhs = deficit**(r//g) * prod(maxima)**(s//g)
                assert lhs <= rhs
                checked += 1
    print("exact chain and index entropy comparisons:", checked)


def extrema():
    eps = Q(1, 10**6)
    delta = Q(1, 500)
    count = 0
    for t, u in product((Q(0), Q(1, 3), Q(99, 100)), repeat=2):
        for e1, e2, e3 in product((-eps, eps, Q(0)), repeat=3):
            a1 = u - Q(455, 1000)*delta + e1
            a2 = u - Q(455, 1000)*delta + e2
            gain = 3 + t - 2*u - Q(15, 100)*delta + e3
            assert gain > 0
            x = (3 + t - a1 - a2 - gain)/delta - Q(105, 100)
            y = (u - (2*a1 + a2)/3)/delta - Q(45, 100)
            assert 0 < x < Q(1, 50) and 0 < y < Q(1, 50)

            vertices = [(Q(1, 10)+z, Q(95, 100)) for z in (0, x)]
            vertices += [(Q(45, 100)+z+v, Q(45, 100)+z-2*v)
                         for z in (0, y) for v in (-Q(1, 100), Q(1, 100))]
            rates = [(a1+delta*r, a2+delta*s) for r, s in vertices]
            assert max(r+s for r, s in rates) + gain == 3+t
            assert max(2*r+s for r, s in rates) == 3*u
            v = (a2-a1)/(3*delta)
            assert abs(v) < Q(1, 100)
            assert a1+delta*(Q(45, 100)+y+v) == u
            assert a2+delta*(Q(45, 100)+y-2*v) == u
            count += 1
    print("exact simultaneous support and diagonal calibrations:", count)


def primitive():
    u, v, delta = Q(1234, 7), Q(6, 19), Q(1, 2153)
    h = 25
    directions, scores, segments = [], [], []
    for i in range(1, 129):
        n = 2**(4*(i+h))
        m = n+(n >> i)+1
        assert gcd(m, n) == 1
        s = Q(m, n)
        phi = Q(1, 2)+s/4+(s-1)**2/16
        x = Q(1, 4)+(s-1)/8
        y = phi-s*x
        t = Q(i % 7, 7)
        base = m*u+n*v+n*delta*phi
        c = int(base)+2
        eta = (c+t-base)/(n*delta)
        assert 0 < eta < Q(1, 2**(2*i+6))
        assert m*u+n*v+n*delta*(phi+eta) == c+t
        directions.append(s)
        scores.append(phi+eta)
        segments.append((x, y+eta))
    for s, score in zip(directions, scores):
        assert score == max(s*x+y for x, y in segments)
    print("exact primitive weighted calibrations:", len(directions))


if __name__ == "__main__":
    dilution()
    extrema()
    primitive()
