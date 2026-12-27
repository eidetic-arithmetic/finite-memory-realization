"""Exact checks for regions-audit.tex. Run with Python 3, no dependencies."""
from itertools import product
from fractions import Fraction as Q


def binary():
    # For either colour, enumerate the supports needed by binary NS.
    # For any feasible NS table keep every singleton marginal, set each
    # variable marginal fair, and choose a supported matching at each
    # variable-variable pair. Conversely these choices give a table.
    choices = (1, 2, 3)  # bit masks
    types = []
    for a, b, c, d in product(choices, repeat=4):
        masks = []
        for x, y in product((a, b), (c, d)):
            if x == y == 3:
                masks.append((9, 6))
            else:
                masks.append((sum(1 << (2*i+j) for i, j in product(range(2), repeat=2)
                                  if (x >> i) & 1 and (y >> j) & 1),))
        for z in product(*masks):
            types.append(sum(v << (4*i) for i, v in enumerate(z)))
    possible = bytearray(65536)
    for mask in types:
        free = 65535 ^ mask
        t = free
        while True:
            possible[mask | t] = 1
            if t == 0:
                break
            t = (t - 1) & free
    pure = [z for z in types if z.bit_count() == 4]
    assert len(pure) == 16
    full = strict = 0
    for win in range(65536):
        if not (possible[win] and possible[65535 ^ win]):
            continue
        full += 1
        vals = [(z & win).bit_count() for z in pure]
        if (min(vals), max(vals)) == (0, 4):
            continue
        strict += 1
        assert (min(vals), max(vals)) == (1, 3)
        pairs = [(win >> (4*i)) & 15 for i in range(4)]
        assert set(pairs) == {6, 9} and pairs.count(6) % 2 == 1
    assert strict == 8
    print("Binary Boolean tables, both NS endpoints, strict:", 65536, full, strict)


def ternary():
    # Two groups of six. The sign matrix on each active square is
    # J - 2F with F the opposite-point permutation. Eigenvalues 4, +/-2.
    # Symbol 2 is the unique opposite label, 0/1 the active bit.
    # Entries are twice the rational payments. Against each of 3^12
    # deterministic first responses optimize each second question separately.
    def entry(x, y, a, b):
        i, j = x // 6, y // 6
        u, v = i ^ (a == 2), j ^ (b == 2)
        if u != v:
            return 1
        loss = i == j == u and ((a ^ b) != (abs(x-y) == 3))
        return 2 * (u ^ loss)

    # Precompute the three second-player scores for one half-string at a time.
    def half(start):
        for bits in product(range(3), repeat=6):
            rows = [tuple(sum(entry(start+i, y, a, b) for i, a in enumerate(bits))
                          for b in range(3)) for y in range(12)]
            yield bits, rows

    left, right = list(half(0)), list(half(6))
    low, high, total = 12, 276, 0
    counts = [0, 0]
    for first, x in left:
        for last, y in right:
            total += 1
            lo = hi = 0
            for (a,b,c), (d,e,f) in zip(x,y):
                u, v, w = a+d, b+e, c+f
                lo += min(u,v,w)
                hi += max(u,v,w)
            assert low <= lo <= hi <= high
            for j, target, op in ((0,low,min),(1,high,max)):
                if (lo,hi)[j] == target:
                    counts[j] += 1
                    for a, s, t in zip(first+last,x,y):
                        z = [v+w for v,w in zip(s,t)]
                        assert z[a] == op(z) and z.count(z[a]) == 1
    assert counts == [2,2]
    print("Ternary first strategies, extrema, optimum counts:",
          total, Q(low,288), Q(high,288), counts)


def budgets():
    # Check the exact minimum formulas where their hypotheses overlap.
    cases = 0
    for denominator in range(2, 42):
        for i in range(denominator):
            for j in range(i+1,denominator+1):
                a, b = Q(i,denominator), Q(j,denominator)
                if a == 0 and b == 1:
                    continue
                u, v = 1/(1-a), 1/b
                k = lambda x: 1 if x == 1 else int(x)+1
                lower, upper = int(u+v)+1, k(u)+k(v)
                assert lower <= upper <= lower+1
                if a == 0 or b == 1:
                    assert lower == upper
                # Strict sum of square roots below one, by squaring twice.
                x, y = 2*a, 2*(1-b)
                three = 1-x-y > 0 and (1-x-y)**2 > 4*x*y
                if three:
                    assert lower <= 3 <= upper
                if a < Q(1,2) < b and not three:
                    assert upper == 4
                cases += 1
    print("Rational interval budget comparisons:", cases)


if __name__ == "__main__":
    binary()
    ternary()
    budgets()
