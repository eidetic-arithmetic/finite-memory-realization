"""Exact rate, schedule and projection checks for Sections 8 and 9 of bits.tex."""
from fractions import Fraction as F
from itertools import product
from random import Random

from check_bit_bases import masks, all_flags, rank

RHO = F(3, 7)
RBASE = F(4, 11)
POOL = F(1, 4)


def rate_map(m, q, x, y):
    d = 11 - F(4, 3*m)*x
    return ((4 - x/(3*m))/d, -(F(3, q) + F(q-1, q*m)*(1-y))/d), d


def inverse(m, q, u, v):
    x = 3*m*(11*u-4)/(4*u-1)
    d = 11 - F(4, 3*m)*x
    return x, 1+(d*v+F(3, q))*F(m*q, q-1)


def rates():
    count = 0
    for m, q in product((8, 64, 95, 407), (8, 16, 128)):
        for i, j, k in product(range(11), repeat=3):
            x, y, z = F(i, 10), F(j, 10), F(k, 10)
            left, d = rate_map(m, q, x, y)
            right, e = rate_map(m, q, 1-y, x)
            assert inverse(m, q, *left) == (x, y)
            target = (z*x+(1-z)*(1-y), z*y+(1-z)*x)
            centre, dmid = rate_map(m, q, *target)
            assert dmid == z*d+(1-z)*e
            assert all(v*dmid == z*d*s+(1-z)*e*t
                       for v, s, t in zip(centre, left, right, strict=True))
            pool = 4-F(4, 3*m)*x
            assert pool+x/m == (3+pool/4) == left[0]*d
            count += 1
    print("Projective inverses, combinations and pool sizes", count)


def short_pool():
    rng = Random(33718)
    cases = short = 0
    for q in (8, 16, 128):
        for _ in range(1200):
            r = RBASE+F(1, 64*q)
            m = rng.randint(25*q, 100*q)
            n = rng.randrange(1, 100)
            x = F(rng.randrange(n+1), n)
            y = F(rng.randrange(n+1), n)
            h, l = rng.randrange(80), rng.randrange(8*n+1)
            total = 7*n+h+l
            s = F(2, q)+F(rng.randrange(20), 6)
            first = min(3*n+l*POOL, l+n*x/m)+r*h
            d1 = 3*n+l*POOL+r*h-first
            delta = l-n*(4-F(4, 3*m)*x)
            assert delta >= -4*d1/3
            assert first <= r*total
            point, _ = rate_map(m, q, x, y)
            bound = max(s*POOL, s*r-r/q, s*point[0]+point[1])
            support = s*first-(3*n+r*h-d1)/q-F(q-1, q*m)*(1-y)*n
            assert support <= total*bound-s*d1/3
            cases += 1
            short += delta < 0
    print("Weighted mixtures, short pools", cases, short)


def flag_groups():
    # The triple construction is the concatenation of the three one-bit rows.
    flags = list(all_flags())
    col = {f: masks(*f) for f in flags}
    grouped = {}
    for fs in product(flags, repeat=3):
        key = fs[0][:2]
        if any(f[:2] != key for f in fs):
            continue
        vector = tuple(a for f in fs for a in col[f])
        assert sum(vector) == 288 and len(vector) == 672
        grouped[fs] = vector
    assert len(set(grouped.values())) == len(grouped)
    for v in (160, 248, 432):
        pool = [{i for i in range(v) if i % 4 == e} for e in range(4)]
        u = int(RBASE*v)+1
        assert RBASE < F(u, v) < F(3, 8)
        high = [{(i+j) % v for i in range(u)} for j in range(v)]
        assert all(p - h and h - p for h, p in product(high, pool))
        assert len({frozenset(row) for row in high}) == v
        for i in range(v):
            assert sum(i in h for h in high) == u
    print("Three-bit graph flags and distinct patterns", len(grouped))


def ceiling_groups():
    # One point with both generators fixing it. The code has three source
    # bits. Each canonical row reads a basis. Apply all cyclic schedules.
    bits = (1, 2, 4, 3, 3, 5, 5)
    sites = [("L", 0, 1, None), ("R", 1, None, 1), ("R", 2, None, 1)]
    sites.extend(("D", j, 1, 1) for j in (1, -1, 2, -2))
    rows = list(zip(*(masks(*f) for f in sites), strict=True))
    rows = rows*3
    assert all(rank(x for x, b in zip(bits, row, strict=True) if b) == 3 for row in rows)
    groups = 0
    for b in range(1, 8):
        for c in range(1, b+1):
            assigned = rows*c
            u = b*len(rows)
            d = F(c, b)*RHO*u
            loads = [sum(column) for column in zip(*assigned, strict=True)]
            assert loads == [d]*len(bits)
            # Cyclic shifts give every receiver each row exactly once.
            assert sum(sum(row) for row in assigned) == d*len(bits)
            groups += 1
    print("Exact first-ceiling assignments", groups)


if __name__ == "__main__":
    rates()
    short_pool()
    flag_groups()
    ceiling_groups()
