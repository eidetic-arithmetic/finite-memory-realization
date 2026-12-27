"""Exact checks for polynomial-channel.tex. Run with Python 3."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb


def seed_design():
    for ell in range(1, 30):
        numerator = sum(comb(ell, i)**2 * (1 << i) for i in range(ell + 1))
        if ell <= 8:
            subsets = combinations(range(2 * ell), ell)
            assert numerator == sum(1 << sum(x < ell for x in s) for s in subsets)
        # (1+sqrt(2))^(2 ell) = a+b sqrt(2).
        a, b = 1, 0
        for _ in range(ell):
            a, b = 3*a+4*b, 2*a+3*b
        assert numerator <= a or (numerator-a)**2 <= 2*b*b
        assert comb(2*ell, ell) * (2*ell+1) >= 4**ell

    # log_2((1+sqrt(2))/2) < 0.272 = 34/125.
    a, b = 1, 0
    for _ in range(125):
        a, b = a+2*b, a+b
    assert a < 2**159 and (2**159-a)**2 > 2*b*b


def rates():
    ell, control, eta = Q(27, 4), Q(47, 10), Q(51, 50)
    assert ell - 2*eta > control
    assert 1 + 2*ell*Q(34, 125) < control
    groups = Q(6, 5)
    assert groups > eta
    targets = 2*ell + 2*groups
    assert targets == Q(159, 10)
    assert 18-targets == Q(21, 10)
    assert eta-1 == Q(1, 50)


if __name__ == "__main__":
    seed_design()
    rates()
    print("polynomial-channel: intersection counts and rates passed")
