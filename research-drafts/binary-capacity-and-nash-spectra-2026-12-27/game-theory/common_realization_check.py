"""Exact checks for the support and projection bounds of common-realization.md."""
from fractions import Fraction as F
from itertools import product


def intervals():
    for k in range(2, 1001):
        l = k+1
        delta = F(1, 8*l**3)
        limit = delta**2/(16*k*k)
        t = 1-F(1, k)
        b = F(1, k)-t*t/(k*l)
        assert (l+1)*delta < F(1, k*l)
        assert (l+1)*(F(1, k)-delta)*(F(1, l)-delta) >= F(1, k)+F(1, 2*k*l)
        assert F(1, l) < b < b+limit < F(1, k)
        assert limit*k*(k*k-1)/2 < F(1, 4*k)
        assert limit < 3*t*t/(4*k*l)
    print("999 exact interval parameter checks")


def projections():
    tests = 0
    for rank in range(1, 11):
        for keep in product((0, 1), repeat=rank):
            # Independent mixtures of extra actions, with different masses.
            x = [F(i+1, rank*(rank+1)) for i in range(rank)]
            y = x[::-1]
            mean_deficit = sum(a*b for a, b in zip(x, y))
            retained = sum(a*b*c for a, b, c in zip(x, y, keep))
            assert (mean_deficit-retained == 0) == all(keep)
            tests += 1
    print(tests, "projections of sharp examples")


def endpoint():
    for n in range(1, 101):
        x, v = F(1, 4*n), F(1, 2)
        best = max(((x+v/n)*a + (x-v/n)*b)/2 for a, b in product((-1, 1), repeat=2))
        assert best == v/n > abs(x) > 0
        for k in range(n+1):
            # The chosen opposite signs give column mean zero.
            payoff = k*v/n**2
            assert (payoff == (best if k else abs(x))) == (k == n)
    print("100 endpoint examples including the empty projection")


if __name__ == "__main__":
    intervals()
    projections()
    endpoint()
