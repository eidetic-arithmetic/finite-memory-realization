"""Sharp hidden-selector bounds, intersecting families, and auxiliary positions."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import comb
from random import Random

from check_graph import powerset, independent


def families():
    tests = 0
    for q in range(3, 12):
        rows = range(q)
        families = []
        prev = F(0)
        for j in range(2, (q+1)//2+1):
            cdf = min(F(1), F(q*(j-1), (q-2)*j))
            mass = (cdf-prev)/q
            prev = cdf
            for x in rows:
                family = {frozenset(t) for t in powerset(rows)
                          if len(t) > q-j or (len(t) >= j and x in t)}
                assert 2*len(family) == 2**q
                assert all(frozenset(rows)-t not in family for t in family)
                assert all(t|{y} in family for t in family for y in rows)
                # Upward closure and exclusion of complements imply intersection.
                families.append((mass, family))
        assert prev == 1
        for t in powerset(rows):
            if t:
                prob = sum(p for p, family in families if frozenset(t) in family)
                assert 1+(q-2)*prob+(len(t) == q) == len(t)
                tests += 1
    print("Subset inclusion probabilities", tests)


def comparisons():
    tests = 0
    for q, s, k in product(range(3, 7), (1, 2, 3, 6), range(1, 13)):
        x = F(k, 13)
        e = (1-x**s)/(1-1/(2-x)**s)
        assert e <= 1+F(1, s)
        for ratio in (F(0), F(1, 4), F(1, 2)):
            # Active count scaled to 1. The isolate fraction is ratio.
            c = (1-ratio)*x**s
            h = c+ratio
            for tau in (F(0), x, (1+x)/2, F(1)):
                f = ratio + (1-ratio if tau <= x else c/tau**s)
                assert tau**s*f <= h
                for t in (F(1, 5), F(1, 2), F(4, 5), F(1)):
                    a = (1+(q-2+tau)*t)/q
                    # L=q-1 is a conservative common choice for these prices.
                    assert a**s*(q-1)+min(1, (a/t)**s*f) <= q-1+h
                    tests += 1
    for d in range(1, 8):
        for i in range(1, 12):
            x = F(i, 12)
            # Use convex f(t)=1-(1-t)^(1/d) via perfect dth powers.
            for j in range(1, i):
                a = F(j, 12)
                assert (1-a)/(1-a**d) >= (1-x)/(1-x**d)
                tests += 1
    print("Hidden weighted and convexity comparisons", tests)


def partitions(n, m=0):
    if n == 0:
        yield ()
    else:
        for i in range(m+1):
            for tail in partitions(n-1, max(i+1, m)):
                yield (i,)+tail


def tables():
    rng = Random(286115)
    tables = [(p[:2], p[2:4], p[4:]) for p in partitions(6)]
    assert len(tables) == 203
    tables += [((0, 1, 2), a, b) for a, b in product(permutations(range(3)), repeat=2)]
    tables += [tuple(tuple(rng.randrange(6) for _ in range(4)) for _ in range(3))
               for _ in range(24)]
    tables += [((0, 1, 2, 3, 4), (0, 1, 2, 3, 4), (1, 2, 3, 4, 0))]
    counted = 0
    for rows in tables:
        q, r = len(rows), len(rows[0])
        length, l = 2, r*(q-1)

        @lru_cache(None)
        def beta(projected):
            k = len(next(iter(projected)))
            return independent([{tuple(rows[x][v] for x, v in zip(a, b, strict=True))
                                 for a in projected} for b in product(range(r), repeat=k)])

        alpha = [beta(frozenset(product(range(q), repeat=j))) for j in range(length+1)]
        all_first = tuple(product(range(q), repeat=length))
        target = q**length*sum(comb(length, j)*l**(length-j)*a for j, a in enumerate(alpha))
        for a in powerset(all_first):
            if a:
                count = l*l+beta(frozenset(a))
                for j in range(2):
                    count += l*beta(frozenset((word[j],) for word in a))
                assert len(a)*count <= target
                counted += 1
    print("Hidden tables and all nonempty first books at the sharp threshold", len(tables), counted)


if __name__ == "__main__":
    families()
    comparisons()
    tables()
