#!/usr/bin/env python3
"""Exact algebraic checks for fixed-spectrum.tex. Standard library only.

Rational sample parameters check the identities, not the existence of
noncomputable classes, laws on infinite products or Medvedev reductions.
"""
from fractions import Fraction as F
from itertools import product, combinations

theta = F(3, 7)
r = 3 - theta
zero4 = (F(0),) * 4
zero2 = (F(0),) * 2


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def unit(n, k):
    return tuple(F(i == k) for i in range(n))


def mix(a, b, t):
    return tuple(x*(1-t)+y*t for x, y in zip(a, b, strict=True))


def rank(rows):
    rows = [list(map(F, x)) for x in rows]
    k = 0
    for j in range(len(rows[0])):
        i = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[k], rows[i] = rows[i], rows[k]
        for i in range(k+1, len(rows)):
            t = rows[i][j]/rows[k][j]
            rows[i] = [x-t*y for x, y in zip(rows[i], rows[k], strict=True)]
        k += 1
    return k


def P(x=zero4, h=zero2):
    return (1, 0, *x, 0, 0, 0, *h)


def S(z, loss):
    return (0, 0, *zero4, z, loss, 0, *zero2)


def O(w):
    return (0, 1, *zero4, 0, 0, w, *zero2)


def own(a, b, row):
    p, o, *unused = a
    z, loss, w = a[6:9]
    return (dot(a[2:6], b[2:6])+dot(a[9:], b[9:])-p-loss
            + w*(1-b[0])-o*b[6]-b[8]-int(row)*p*(1-b[0]))


def report(a, b):
    return own(a, b, True), own(b, a, False)


def probe_ranks():
    for n in (9, 11):
        probes = [(F(0),)*11]+[unit(11, i) for i in range(n)]
        for side in (0, 1):
            def vector(a):
                return [u for b in probes for u in (report(a, b) if side == 0
                                                     else report(b, a))]
            origin = vector(probes[0])
            assert rank([[x-y for x, y in zip(vector(a), origin, strict=True)]
                         for a in probes[1:]]) == n


def outer():
    vs = [tuple(s*x for x in unit(4, i)) for i in range(4) for s in (-4, 4)]
    vs += [tuple(F(4, 5)*(3*x+4*y) for x, y in zip(unit(4, i), unit(4, j),
                                                   strict=True))
           for i, j in combinations(range(4), 2)]
    assert rank([[v[i]*v[j] for i in range(4) for j in range(i, 4)]
                 for v in vs]) == 10
    nodes = [P(x) for x in vs]+[S(z, l) for z, l in product((0, 1), repeat=2)]
    nodes += [O(-1), O(3)]
    for a, b in product(nodes, repeat=2):
        for pay in report(a, b):
            assert pay <= 15 and (pay == 15) == (a == b and a[0] == 1)
    assert rank([[report(P(x), P(y))[0]+1 for x in vs] for y in vs]) == 4


def test_model(commuting):
    special = O(r) if commuting else S(theta, 0)
    units = [P(unit(4, i)) for i in range(4)]+[P(h=unit(2, i)) for i in range(2)]
    nodes = units+[P(), S(0, 1), S(1, 1), S(theta, 0), O(-1), O(F(-1, 2))]
    if commuting:
        nodes += [S(0, 0), S(1, 0), special]
    nodes += [mix(a, special, F(2, 5)) for a in nodes]
    nodes += [mix(units[0], units[1], F(1, 2))]
    for a, b in product(nodes, repeat=2):
        gains = []
        for i, (x, y) in enumerate(((a, b), (b, a))):
            p, o = x[:2]
            q, z, l, w = y[0], y[6], x[7], x[8]
            gain = own(special, y, not i)-own(x, y, not i)
            if commuting:
                diff = (r-w)*(1-q)-(1-o)*z+p-dot(x[2:6]+x[9:], y[2:6]+y[9:])+l
                assert gain == diff+(1-i)*p*(1-q)
                assert diff >= ((r-1)*(1-o)+r*o-w+p)*(1-q)+l
            assert gain >= 0
            gains.append(gain)
        assert (gains == [0, 0]) == (a == b and (a in units or a == special))
        if gains == [0, 0]:
            assert report(a, b) == (0, 0)
    # All 16 events on four unequal atoms give all 16 possible masses.
    events = list(product((0, 1), repeat=4))
    weights = [F(2**i, 15) for i in range(4)]
    masses = [dot(weights, z) for z in events]
    assert len(set(masses)) == 16
    gram = []
    for i, x in enumerate(events):
        line = []
        for j, y in enumerate(events):
            spatial = [units[k] if x[k] else special for k in range(4)]
            other = [units[k] if y[k] else special for k in range(4)]
            prices = [report(a, b) for a, b in zip(spatial, other, strict=True)]
            diff = dot(weights, [u-v for u, v in prices])
            z = diff+2*masses[i]-masses[j]+special[8]*(masses[i]-masses[j])
            assert z == dot(weights, [s*t for s, t in zip(x, y, strict=True)])
            line.append(z)
        gram.append(line)
    assert rank(gram) == 4
    return len(nodes)**2


def simulate():
    direction = (F(3, 5), F(4, 5))
    def image(a, sign):
        x = tuple(u+sign*v*w for u, (v, w) in zip(a[2:6], product(direction, a[9:]),
                                                    strict=True))
        return (*a[:2], *x, *a[6:9], *zero2)
    nodes = [P(unit(4, 0)), P(h=(1, 0)), P(h=(F(3, 5), F(4, 5))),
             P(h=(1, -1)), O(r), S(theta, 0), O(-1)]
    nodes += [mix(a, b, F(2, 7)) for a, b in combinations(nodes, 2)]
    for a, b in product(nodes, repeat=2):
        first, second = [report(image(a, s), image(b, s)) for s in (-1, 1)]
        assert mix(first, second, F(1, 2)) == report(a, b)
    return len(nodes)**2


def mixed_test():
    rows, cols = [(1, 0), (0, 2)], [(1, F(1, 2)), (2, -2)]
    matrix = [[dot(x, y) for y in cols] for x in rows]
    assert matrix == [[1, 2], [1, -4]]
    for ten in (True, False):
        laws = []
        for a, b in product(map(F, (-1, 1)), repeat=2):
            if ten:
                x, y = (a, a+2*b), (a, 2*a-3*b)
                assert max(abs(x[0]), abs(y[0])) <= 1
            else:
                x, y = (-a+b, 2*a), (a/2+3*b/2, -2*a)
                assert max(map(abs, x+y)) <= 2
            assert max(map(abs, x+y)) <= 5
            laws.append((x, y))
        for i, j in product(range(2), repeat=2):
            assert sum(x[i]*y[j] for x, y in laws)/4 == matrix[i][j]
            assert sum(x[i] for x, y in laws) == sum(y[j] for x, y in laws) == 0
    price = sum(F(matrix[i][j]*(-1)**(i*j), (1+i)*(1+j))
                for i, j in product(range(2), repeat=2))
    bound = max(a*(c+d)+b*(c-d) for a, b, c, d in product((-1, 1), repeat=4))
    assert price == F(7, 2) and bound == 2
    print("Mixed test: both separate laws pass, joint price 7/2 > 2.")


if __name__ == "__main__":
    mixed_test()
    probe_ranks()
    outer()
    n = test_model(False)+test_model(True)
    print(f"Passed: ranks 9/11, outer symmetric span 10, {n} profile pairs, "
          f"two rank-four indicator matrices, {simulate()} shared-sign cells.")
