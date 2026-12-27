"""Odd threshold, translated perfect codes and the two deficit arguments."""
from fractions import Fraction as F
from itertools import product
from math import ceil
from random import Random

from check_graph import powerset


def reciprocal_root(m, s, denominator=10**8):
    a, b = 0, denominator
    while a + 1 < b:
        mid = (a+b)//2
        if m * mid**s <= denominator**s:
            a = mid
        else:
            b = mid
    assert m*a**s <= denominator**s < m*b**s
    return F(a, denominator), F(b, denominator)


def rounded_threshold():
    floors, ceilings = [], []
    for m in range(2, 6):
        for k, out in ((5//m, floors), (ceil(F(5, m)), ceilings)):
            pair = []
            for x in reciprocal_root(m, 3):
                a = ((22+x)/23)**3
                pair.append((a*min(5, m*k)-k)/(1-a))
            out.append((pair, m))
    for data, left, wanted in ((floors, 7099, 2), (ceilings, 7101, 3)):
        (lo, hi), m = max(data)
        assert m == wanted
        assert F(left, 100) < lo <= hi < F(left+1, 100)
        assert all(up < lo for (_, up), i in data if i != m)
    print("Enclosed thresholds for floors and ceilings", ceil(max(floors)[0][0]),
          ceil(max(ceilings)[0][0]))


def partitions(r, minimum=1):
    if r == 0:
        yield ()
    for k in range(minimum, r+1):
        for tail in partitions(r-k, k):
            yield (k,)+tail


def partition_optimum():
    total = 0
    for r in range(2, 16):
        for m in range(2, r+1):
            best = {}
            for sizes in partitions(r):
                k = len(sizes)
                best[k] = max(best.get(k, 0), sum(min(m, i) for i in sizes))
                total += 1
            assert best == {k: min(r, m*k) for k in range(1, r+1)}
            for a in (F(1, m), F(2, m+1), F(1), F(1, 2)+F(1, 2*m)):
                assert max(a*best[k]-k for k in best) == max(
                    a*best[k]-k for k in {r//m, ceil(F(r, m))})
    print("Partition and breakpoint counts", total)


def translated():
    tested = words = 0
    for m, sizes in ((2, (1, 2, 3)), (3, (1, 2, 3)), (6, (1, 2, 5, 7))):
        n = 3
        # The first tag is a dummy. Every retained first word has one bad row.
        for tags in product(range(len(sizes)), repeat=n):
            box = tuple(product(*(range(min(m, sizes[t])) for t in tags)))
            # A coset of the single-parity code with the best intersection.
            code = max(([v for v in box if sum(v) % m == c] for c in range(m)), key=len)
            assert m*len(code) >= len(box)
            received = {}
            for bad, v in product(range(n), code):
                y = tuple(None if t == 0 else (t, -1 if j == bad else v[j])
                          for j, t in enumerate(tags))
                assert received.setdefault(y, v) == v
                words += 1
            tested += 1
    print("Translated tags and actual observations", tested, words)


def local_count():
    rng = Random(9758815)
    tested = 0
    for n in range(5, 12):
        for _ in range(100):
            raw = [rng.randrange(25) for _ in range(n)]
            weights = sorted((1-F(d, sum(raw)+1) for d in raw), reverse=True)
            end = rng.randrange(3, n+1)
            v, y = weights[0], sum(weights[1:end])
            for subset in powerset(weights[1:end]):
                if not subset:
                    continue
                b = sum(subset)
                # Clear the common denominator in the logarithm comparison.
                ratio = b/y
                assert (v+b)**ratio.denominator >= (v+y)**ratio.numerator
                tested += 1
    print("Exact weighted neighborhood comparisons", tested)


def odd_cycles():
    tests = 0
    for n in (5, 7, 9):
        # All row matchings on an induced cycle, repeated to vary multiplicities.
        family = tuple(set(a) for a in powerset(range(n)) if
                       all((i+1) % n not in a for i in a))
        family += (set(range(0, n-1, 2)),)
        multiplicity = min(sum(i in a for a in family) for i in range(n))
        rng = Random(73812)
        for _ in range(250):
            positions = set(rng.sample(range(len(family)), rng.randrange(len(family)+1)))
            missing = set(range(n)) - set().union(*(
                a for j, a in enumerate(family) if j not in positions))
            assert multiplicity*len(missing) <= (n//2)*len(positions)
            tests += 1
        for r in range(n, 34, 2):
            for i in range(1, 100):
                m = 1+F(i, 100)
                bound = (r-n)*m/2 + F(n, 2) + (n//2)*(m-1)/2
                assert bound <= r*m/2-3*(m-1)/2
                if i >= 50:
                    assert bound <= (r-1)*m/2
                else:
                    assert bound*(1+1/m)/2 <= F(5, 8)*(r-1)
                tests += 1
    print("Odd cycle covers and chord estimates", tests)


if __name__ == "__main__":
    rounded_threshold()
    partition_optimum()
    translated()
    local_count()
    odd_cycles()
