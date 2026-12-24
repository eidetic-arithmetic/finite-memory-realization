"""Exact arithmetic checks independent of the assembled Hankel error formula."""
from itertools import product
from math import prod
from random import Random

from sharp_forecast import Q, Mat, forecast, leverage, parts, envelope


def add(z, w):
    return z[0]+w[0], z[1]+w[1]


def times(z, w):
    return z[0]*w[0]-z[1]*w[1], z[1]*w[0]+z[0]*w[1]


def total(row, weights):
    row = list(row)
    return tuple(sum(w*z[i] for w, z in zip(weights, row)) for i in range(2))


def polynomial(roots):
    v = [parts(1)]
    for a, b in roots:
        q = [parts(0)]+v
        for i, c in enumerate(v):
            q[i] = add(q[i], times((-a, -b), c))
        v = q
    return v


def sequence(roots, initial, stop):
    p = polynomial(roots)
    s = list(initial)
    for k in range(stop-len(roots)):
        v = parts(0)
        for j, (a, b) in enumerate(p[:-1]):
            v = add(v, times((-a, -b), s[k+j]))
        s.append(v)
    return s


def near(z, target, radius):
    return (z[0]-target[0])**2+(z[1]-target[1])**2 <= radius**2


def check_remainders(roots, n):
    m = len(roots)
    for i in range(m):
        v = sequence(roots, [parts(int(j == i)) for j in range(m)], m+n)
        for k, z in enumerate(v[m:]):
            assert near(z, parts(0), leverage(m, k, i))
            if all(a == parts(1) for a in roots):
                assert z == parts((-1)**(m-1-i)*leverage(m, k, i))


def games():
    phases = [parts(z) for z in (1, 0, -1, (0, 1), ("3/5", "-4/5"), ("-1/3", "-2/3"))]
    count = 0
    for m in range(1, 5):
        for z in product(phases, repeat=m):
            check_remainders(z, 7)
            count += 1
    print(count, "ordered root lists, including collisions and zero roots")
    rng = Random(2719315)
    games = 0
    for m in range(1, 6):
        for trial in range(120):
            size = 1 + trial % 9
            roots = rng.choices(phases, k=m)
            initial = [parts((rng.randint(-9, 9), rng.randint(-9, 9))) for i in range(m)]
            s = sequence(roots, initial, 2*m+size)
            e = [Q(rng.randint(1, 8), 25) for i in range(2*m)]
            y = [add(t, times((r, 0), rng.choice(phases))) for t, r in zip(s, e)]
            w = ([0]*(size-1)+[1] if trial % 4 == 0 else [1]*size if trial % 4 == 1
                 else [Q(rng.randint(0, 5), 3) for k in range(size)])
            z, radius = forecast(y, e, w)
            assert near(z, total(s[2*m:], w), radius)
            games += 1
    print(games, "complex forecasts with exact noise, including unequal weights")


def close_modes(m, n, denominator, e=None):
    """Two true signals sharing the same data. Their half-difference alternates."""
    d = 2*m
    e = list(map(Q, e if e is not None else [1]*d))
    roots = [1-Q(j, denominator) for j in range(d)]
    v = Mat([[r**i for r in roots] for i in range(d)])
    c = v.solve(Mat([[(-1)**(d-i-1)*e[i]] for i in range(d)]))
    left = [2*sum(c[i, 0]*roots[i]**j for i in range(m)) for j in range(d+n)]
    right = [-2*sum(c[i, 0]*roots[i]**j for i in range(m, d)) for j in range(d+n)]
    y = [(a+b)/2 for a, b in zip(left, right)]
    assert [abs(a-b)/2 for a, b in zip(left[:d], right)] == e
    return left[d:], right[d:], y[:d], e


def sharpness():
    for m, n in ((1, 6), (2, 4), (3, 7), (4, 8)):
        for w in ([0]*(n-1)+[1], [1]*n):
            records = []
            for h in (10, 100, 1000, 10**6):
                left, right, y, e = close_modes(m, n, h)
                t, radius = forecast(y, e, w)
                a, b = [total(map(parts, row), w) for row in (left, right)]
                assert near(t, a, radius) and near(t, b, radius)
                ratio = (a[0]-b[0])/(2*radius)
                records.append(round(float(ratio), 8))
            assert ratio > Q(9999, 10000)
            print(f"m={m}, n={2*m+n-1}, {'sum' if w[0] else 'point'}", records)
    left, right, y, e = close_modes(3, 7, 100, range(1, 7))
    w = [1, 0, 3, 0, 0, 2, 5]
    z, radius = forecast(y, e, w)
    for v in (left, right):
        assert near(z, total(map(parts, v), w), radius)


def lagrange():
    for d in range(2, 19, 2):
        for n in range(d, d+13):
            v = sum(abs(prod(Q(n-j, i-j) for j in range(d) if i != j))*(i+1)
                    for i in range(d))
            assert v == envelope(range(1, d+1), [0]*(n-d)+[1])
    print("117 independent Lagrange evaluations")


if __name__ == "__main__":
    lagrange()
    games()
    sharpness()
