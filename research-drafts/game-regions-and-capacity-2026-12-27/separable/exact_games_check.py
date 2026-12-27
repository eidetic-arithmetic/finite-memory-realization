"""Rational checks of the two calibration identities and a first-participation bound."""

from fractions import Fraction as F
from itertools import product
from math import lcm
from random import Random


def cyclic(labels):
    # A compressed description of a symmetric partition of Z/N.
    size = 2*lcm(*(x.denominator for x in labels))
    counts = [x*size for x in labels]
    assert sum(counts) == size and all(x % 2 == 0 for x in counts)
    assert counts[0] >= 2
    counts[0] -= 2
    assert sum(x//2 for x in counts) == size//2 - 1
    # The counts for 0 and N/2 were removed from class zero.
    return size


def calibration():
    checks = 0
    for m, den, gap in product([32, 50, 83], [7, 15, 29], [0, 1, 2]):
        for i in range(1, den-gap):
            x, y, r = F(i, den), F(i+gap, den), F(i, 4*den)
            floor_x, floor_y = int(2**m*x), int(2**m*y)
            b = F(5 if gap else 2, 8)
            targets = [F(1, 4)+(2**m*x-floor_x)/8, b+(2**m*y-floor_y)/8]
            assert 0 < targets[0] <= targets[1] < 1
            delta = F(1, (m+1)**2)
            q, c = (F(2, 5)+delta*z for z in targets)
            theta = 8/(2**m*delta)
            a, d = x-theta*q, y-theta*c
            active = (d-a)/(1-r)
            win = (a-r*d)/(1-r)
            loss = 1-theta-d
            assert min(theta, win, loss) > 0 and active >= 0
            assert theta*q+active*r+win == x and theta*c+active+win == y
            assert bool(active) == bool(gap)
            cyclic([win, active, theta, loss])
            checks += 1
    return checks


def partial():
    # Joint participation tables with fixed marginals.
    rng = Random(437)
    for _ in range(300):
        n, m = rng.randint(2, 9), rng.randint(2, 9)
        a = [rng.choice([0, 0, 1, 3, 10, 12]) for i in range(n)]
        b = [rng.choice([0, 1, 3, 5, 12]) for j in range(m)]
        alpha, beta = F(sum(a), 12*n), F(sum(b), 12*m)
        success = ratio = F(0)
        for x, y in product(a, b):
            both = rng.randint(max(0, x+y-12), min(x, y))
            win = rng.randint(0, both)
            join = x+y-both
            success += F(win, 12*n*m)
            if join:
                ratio += F(win, join*n*m)
        for k in range(1, 9):
            assert success <= (alpha+beta)*(F(1, k)+2*k*ratio)


if __name__ == "__main__":
    partial()
    print("300 partial tables, 2400 bounds,", calibration(), "calibrations")
