"""Exact checks for the positive remainder and polynomial recovery in rare.tex."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod

from fourth_root_check import solve


def elementary(xs, diffuse, n):
    # Direct subset sum with the required number of diffuse draws.
    return sum(prod(a)*diffuse**(n-l)/factorial(n-l)
               for l in range(min(len(xs), n)+1) for a in combinations(xs, l))


def polynomial(xs, s, diffuse=Q(0)):
    return [(-1)**(s-j)*elementary(xs, diffuse, s-j) for j in range(s+1)]


def evaluate(coeff, x):
    return sum(a*x**k for k, a in enumerate(coeff))


def remainders():
    cases = 0
    for n in range(6):
        for x in combinations_with_replacement([Q(1, 8), Q(1, 50), Q(1, 2000)], n):
            for w in (Q(0), Q(1, 40)):
                for s in range(8):
                    v = polynomial(x, s, w)
                    values = [evaluate(v, a) for a in x]
                    for i, a in enumerate(values):
                        assert (-1)**s*a == elementary(x[:i]+x[i+1:], w, s)
                    mass = sum(a*abs(b) for a, b in zip(x, values)) + w*abs(v[0])
                    assert mass == (s+1)*elementary(x, w, s+1)
                    cases += 1
    print(cases, "positive remainders including diffuse mass")


def multiply(a, b):
    r = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i+j] += x*y
    return r


def reduce_mod(p, d):
    r = list(p)
    for i in range(len(p)-1, len(d)-2, -1):
        f = r[i]/d[-1]
        for j in range(len(d)):
            r[i-j] -= d[-1-j]*f
        assert r[i] == 0
    return (r+[Q(0)]*len(d))[:len(d)-1]


def basis(n):
    return [Q(0)]*n+[Q(1)]


def recover():
    cases = 0
    for h in range(1, 7):
        for x in ((Q(1, 9),)*h, tuple(Q(1, 9+i) for i in range(h))):
            p = polynomial(x, h)
            for small in ((), (Q(0), Q(1, 100)), (Q(1, 400),)*3):
                s = polynomial(small, len(small))
                for k in range(1, h+1):
                    d = [comb(i, k-1)*p[i] for i in range(k-1, len(p))]
                    for j in (1, k+3, 2*k+4):
                        a = [Q(0)]*j+s
                        n = h-k+1
                        columns = [reduce_mod([Q(0)]*t+a, d) for t in range(n)]
                        for b in (0, 1, 2*h+2):
                            rhs = reduce_mod(basis(b), d)
                            u = solve([list(row)+[y] for row, y in zip(zip(*columns), rhs)])
                            assert len(u) == n and reduce_mod(multiply(a, u), d) == rhs
                            cases += 1
    print(cases, "polynomial inversions including repeated roots and zero weights")


if __name__ == "__main__":
    remainders()
    recover()
