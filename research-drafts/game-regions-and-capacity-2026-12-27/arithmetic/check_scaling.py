"""Exact counting checks for scaling.tex. No search over strategies."""
from fractions import Fraction as Q
from itertools import product
from math import lcm


def prices():
    count = 0
    d = 8
    m = 32
    weights = ((Q(3, 2), Q(-2, 5)), (Q(-2, 5), Q(1, 8)))
    linear = (Q(3, 7), Q(-4, 9))
    constant = Q(11, 6)
    D = 2*m*d*d
    C = constant + sum(weights[i][i] for i in range(2))
    L = 2*(abs(weights[0][1]) + sum(map(abs, linear)))
    low = 2*m*d + L - C
    high = D-L-C
    for k in [low, (low+high)/2, Q(1754), high]:
        N = lcm(m*4, k.denominator, low.denominator,
                *(x.denominator for x in linear + weights[0]))*m*4
        tests = [N*abs(x)/m for x in (*linear, weights[0][1])]
        assert all(t.denominator == 1 and 0 < t <= N for t in tests)
        untested = (d*(d-1)*N*N)//2 - sum(t*N for t in tests)
        add = (k-low)*N*N/(4*m)
        assert add.denominator == 1 and 0 <= add <= untested
        for x, y in product((-1, 1), repeat=2):
            bell = C+2*linear[0]*x+2*linear[1]*y+2*weights[0][1]*x*y
            wins = d*N*N+2*add
            if x == 1:
                wins += 2*tests[0]*N
            if y == -1:
                wins += 2*tests[1]*N
            if x*y == -1:
                wins += 2*tests[2]*N
            assert D*wins/(d*N)**2 == k+bell
            count += 1
    return count


def tracks():
    count = 0
    for r in range(1, 20):
        t = 2**r
        vals = [min(1, Q(2**j, t)) for j in range(40)]
        bits = [int(x >= Q(3, 4)) for x in vals]
        assert t*vals[0] == 1 and bits.index(1) == r
        for j in range(len(vals)-1):
            assert vals[j+1] == bits[j]+2*(1-bits[j])*vals[j]
            assert bits[j] <= bits[j+1]
            assert abs(vals[j]-Q(3, 4)) >= Q(1, 4)
        for B, n in product((2, 3, 7), range(25)):
            scale = 2**(B*r)
            end = 2**(B*(n+1))
            for digit in (0, 1, end//4, end-1):
                x = Q(digit, end)
                for u in (0, Q(3, 7), 1):
                    v = (1+Q(u))/(4*scale)
                    if 1 in bits[:n+1]:
                        assert (x < v) == (4*scale*x - 1 < u)
                        assert (x > v) == (4*scale*x - 1 > u)
                    else:
                        assert (x < v) == (x == 0)
                        assert (x > v) == (x > 0)
                    count += 1
    return count


if __name__ == "__main__":
    print(f"{prices()} weighted counts, {tracks()} parameter and digit checks passed.")
