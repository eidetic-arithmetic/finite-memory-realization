"""Check both compressed formulations against explicit finite solves.

--large repeats the longer short-stencil diagnostics. These are not proofs
of a precision rule. The very large single-mode point example uses the
proved tolerances, and reuses identical segments exactly.
"""
import argparse
from random import Random

from fast_forecast import Q, parts, interval, solve, lagrange, cumulative, nodes, Precision
from sharp_forecast import forecast, leverage
from sharp_check import sequence, total, near, close_modes


def linear():
    count = 0
    for m in range(1, 4):
        y = [(i+1, 2-i) for i in range(2*m)]
        e = [Q(i+1, 7) for i in range(2*m)]
        for n in range(2*m, 2*m+10):
            for prefix in (0, 1):
                a, q, _ = solve(y, e, n, prefix=prefix, uncompressed=True)
                z, r = forecast(y, e, [prefix]*(n-2*m)+[1])
                assert (a, q) == (z, r)
                count += 1
    print(count, "exact eliminations agree with the dense solve")
    for m, n in ((1, 7), (2, 7), (3, 12), (4, 15)):
        for h in (100, 1000):
            left, right, y, e = close_modes(m, n+1-2*m, h)
            for prefix in (0, 1):
                w = [prefix]*(n-2*m)+[1]
                a, q, _ = solve(y, e, n, prefix=prefix, bits=48)
                z, r = forecast(y, e, w)
                assert q == r and near(a, z, r/2**48)
                for data in (left, right):
                    assert near(a, total(map(parts, data), w), r)
    print("16 close-root binary solves agree within 2^-48 of the allowance")


def blocks():
    for d in range(1, 8):
        sums = cumulative(d)
        for k in range(50):
            assert sums(k) == [sum(leverage(d, r, i) for r in range(k+1)) for i in range(d)]
    rng = Random(3701)
    for _ in range(60):
        h = rng.randrange(1, 12)
        x = Q(rng.randrange(-50, 51), 100)
        w = lagrange(x, h)
        for i in range(2*h+1):
            assert sum(a*j**i for a, j in zip(w, range(-h, h+1))) == x**i
    for _ in range(150):
        t = 10**18+rng.randrange(1000)
        l = 1 << rng.randrange(27)
        k = rng.randrange(t//l)*l
        m = rng.randrange(1, 20)
        spec = Precision(13, 64, Q(0), 0)
        plan = nodes(k, l, t, m, spec)
        if plan:
            starts, w = plan
            assert all(0 <= s <= t-l and s % l == 0 for s in starts)
            assert max(abs(s-k) for s in starts)*64*m <= min(k, t-k-l)
            for i in (0, 1, 12):
                assert sum(b*s**i for b, s in zip(w, starts)) == k**i
    print("350 cumulative weight checks, 60 stencils and 150 grid requests")


def residues():
    roots = [parts((0, 1)), parts(("3/5", "-4/5"))]
    count = 0
    for m in (1, 2):
        s = sequence(roots[:m], [parts(41), parts((5, -12))][:m], 40)
        for length in (2*m, 6*m+1, 8*m+2):
            e = [Q(i+1, 100) for i in range(length)]
            y = [(a+v, b) for (a, b), v in zip(s, e)]
            for n in (length, length+1, length+5):
                for point in (True, False):
                    a, r = interval(m, y, e, n, point=point)
                    expected = s[n] if point else total(s[length:n+1], [1]*(n+1-length))
                    assert near(a, expected, r)
                    count += 1
    print(count, "checks of end residues and interval sums")


def large_point():
    amplitude = 2**100
    n = 2**60
    y = [amplitude, (0, amplitude)]
    z, cost, stats = solve(y, [1, 1], n)
    assert cost == 2*n-1 and near(z, parts(amplitude), cost)
    assert stats["atoms"] == 1 and stats["steps"] == 60
    assert z[1] == 0 and 2**21-1 < amplitude-z[0] < 2**21+1
    print("date 2^60, unit phase i, error", float(amplitude-z[0]), stats)


def shorter(large):
    # Deliberately weaker parameters so a small run exercises interpolation.
    # No universal guarantee attaches to these runs.
    for m, prefix, dates in ((1, True, [256, 4096, 2**18]),
                             (2, False, [256, 4096, 2**14]),
                             (2, True, [256, 4096, 2**14])):
        for n in dates if large else dates[:1]:
            intercept, slope = (2**18, 0) if m == 1 else (2**20, 2**19)
            y = [intercept+k*slope for k in range(2*m)]
            z, cost, stats = solve(y, [1]*len(y), n, prefix=prefix, trial=(7, 3))
            expected = (intercept+n*slope if not prefix else
                        (n+1-2*m)*(2*intercept+(2*m+n)*slope)//2)
            assert stats["interpolations"] and stats["atoms"] < n+1-2*m
            assert near(z, parts(expected), cost)
            print("diagnostic", m, "sum" if prefix else "point", n, stats,
                  "observed fraction", float(abs(z[0]-expected)/cost))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    args = parser.parse_args()
    linear()
    blocks()
    residues()
    large_point()
    shorter(args.large)
