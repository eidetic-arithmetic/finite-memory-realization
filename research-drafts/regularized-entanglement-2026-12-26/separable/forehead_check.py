"""Exact finite tests accompanying forehead.tex. Run with Python 3."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod


def subsets(xs):
    xs = tuple(xs)
    for mask in range(1, 1 << len(xs)):
        yield tuple(x for i, x in enumerate(xs) if (mask >> i) & 1)


def subgroups(q, n):
    """All subgroups of (Z/q)^n, without assuming they are free."""
    elems = tuple(product(range(q), repeat=n))
    trivial = frozenset([(0,) * n])
    todo, seen = [trivial], {trivial}
    while todo:
        u = todo.pop()
        for x in elems:
            if x in u:
                continue
            v = frozenset(tuple((a + k*b) % q for a, b in zip(y, x))
                          for y in u for k in range(q))
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return tuple(seen)


@lru_cache(None)
def pivot(u, backward, i):
    return frozenset(x[i] for x in u
                     if not any(x[i+1:] if backward else x[:i]))


def check_pivots():
    tests = tight = 0
    for q, n, t in [(2, 3, 3), (4, 2, 3), (2, 2, 4)]:
        groups = subgroups(q, n)
        assert len(groups) == {(2, 3): 16, (4, 2): 15, (2, 2): 5}[q, n]
        for us in product(groups, repeat=t):
            # For a character on the last group, the mean is one iff
            # it is trivial there. Compute bias by counting kernels.
            hits = Counter()
            for x in product(*us):
                hits[sum(prod(c) for c in zip(*x)) % q] += 1
            assert hits[1] == hits[q-1]
            bias = Q(hits[0] - hits[q//2], prod(map(len, us)))
            assert bias >= 0
            for tail in product((False, True), repeat=t-2):
                signs = (False, True) + tail
                bad = 0
                for i in range(n):
                    ps = [pivot(u, s, i) for u, s in zip(us, signs)]
                    bad += any(prod(c) % q for c in product(*ps))
                bound = (1 - Q(1, 2**(t-1)))**bad
                assert bias <= bound
                tight += int(bad > 0 and bias == bound)
                tests += 1
    assert tight
    print("triangular bias estimates", tests, "positive-length equalities", tight)


def check_splitting():
    # Anchored extension from proper faces of every binary 3-cube.
    total = ok = 0
    for values in product(range(4), repeat=8):
        # At every proper face, the extension automatically agrees.
        mixed = sum((-1)**i.bit_count()*x for i, x in enumerate(values)) % 4
        prediction = sum(((-1)**(2-i.bit_count()))*values[i]
                         for i in range(7)) % 4
        assert (mixed == 0) == (prediction == values[7])
        assert (mixed % 2 == 0) == ((prediction-values[7]) % 2 == 0)
        ok += mixed == 0
        total += 1
    assert ok == 4**7
    print("anchored decompositions mod four", ok, "of", total)


def check_staircase():
    # Every subgroup and every single-column rectangle for vector times bit.
    for d in (2, 3):
        letters = list(product(range(2), repeat=d))
        hs = subgroups(2, d)
        regions = {}
        for h in hs:
            sizes = set()
            for a in subsets(letters):
                for b in subsets(range(2)):
                    diff = {tuple((z-w)*(i-j) % 2 for i, j in zip(x, y))
                            for x, y, z, w in product(a, a, b, b)}
                    if diff <= h:
                        sizes.add((len(a), len(b)))
            both = max(r for r, k in sizes if k == 2)
            one = max(r for r, k in sizes if k == 1)
            assert both == len(h) and one == 2**d
            regions[h] = (both.bit_length()-1, one.bit_length()-1)
        for k in range(d+1):
            possible = [h for h in hs if regions[h][0] >= k]
            assert min(map(len, possible)) == 1 << k
        # h=(d-1,1) leaves m=2^(d-1) in spite of every parity
        # being perfectly predictable on some sources at these rates.
        chars = letters[1:]
        for c in chars:
            kernel = frozenset(x for x in letters
                               if not sum(i*j for i, j in zip(c, x)) % 2)
            assert regions[kernel][0] >= d-1
        print("vector bits", d, "subgroups", len(hs), "joint minimum", 2**(d-1))


def check_dependence():
    for n in range(2, 9):
        words = range(2**n)
        counts = Counter(x for x, y in product(words, repeat=2)
                         if (x & y).bit_count() % 2 == 0)
        assert max(counts.values()) * 2**(n-1) <= sum(counts.values())
        assert sum(counts.values()) == 2**(2*n-1) + 2**(n-1)
        # Independent uniform even-parity rows have dependent columns.
        even = [x for x in words if x.bit_count() % 2 == 0]
        bias = sum((-1)**((x & y).bit_count()) for x, y in product(even, repeat=2))
        assert bias == len(even) * (1 + int(n % 2 == 0))
    print("row versus column independence and conditioning checks through n=8")


if __name__ == "__main__":
    check_pivots()
    check_splitting()
    check_staircase()
    check_dependence()
