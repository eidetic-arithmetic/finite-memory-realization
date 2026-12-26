"""Rational finite checks for recursive.tex, standard library only."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod


def draw(p, r):
    for labels in product(range(len(p)), repeat=r):
        yield labels, prod(p[i] for i in labels)


def check_collisions(p, r):
    q = [Q(0) for _ in p]
    mean = moment2 = Q(0)
    for x, a in draw(p, r):
        for y, b in draw(p, r):
            pairs = [i for i in x for j in y if i == j]
            mean += a*b*len(pairs)
            moment2 += a*b*len(pairs)**2
            if pairs:
                q[pairs[0]] += a*b
    assert mean == r*r*sum(t*t for t in p)
    assert sum(q) * moment2 >= mean**2
    assert moment2 == mean + 2*r*r*(r-1)*sum(t**3 for t in p) + \
        r*r*(r-1)**2*sum(t*t for t in p)**2
    for mask in product((0, 1), repeat=len(p)):
        lift = sum(t*good for t, good in zip(q, mask))
        count = r*r*sum(t*t*good for t, good in zip(p, mask))
        assert 0 <= count - lift <= moment2 - mean


def check_lists(p, r):
    # One child measurement returns two leaf indices, possibly coincident.
    options = [(i, x) for i in range(len(p)) for x in ((0, 0), (0, 1), (1, 1))]
    weights = [p[i] * Q(1 if x[0] == x[1] else 2, 4) for i, x in options]
    laws = defaultdict(Q)
    probs = defaultdict(Q)
    for row, w in draw(weights, r):
        leaves = frozenset(2*options[j][0]+k for j in row for k in options[j][1])
        laws[leaves] += w
        for i in leaves:
            probs[i] += w
    assert sum(laws.values()) == 1
    missed = Q(0)
    for i in range(len(p)*2):
        s = p[i//2] * Q(3, 4)
        assert probs[i] == 1 - (1-s)**r
        missed += r*s - probs[i]
        for j in range(2*len(p)):
            if i//2 != j//2:
                prob = sum(w for S, w in laws.items() if i in S and j in S)
                assert prob <= r*r * s * p[j//2]*Q(3, 4)
                if max(probs[i], probs[j]) <= Q(1, 2):
                    assert prob <= 4*probs[i]*probs[j]
    assert 0 <= missed/(2*r) <= r*sum(t*t for t in p)
    # Any fixed orientation for the edge count is allowed.
    edges = [(i, (i+1) % (2*len(p))) for i in range(2*len(p))]
    exp = moment2 = gap = Q(0)
    for A, w in laws.items():
        for B, v in laws.items():
            n = sum(i in A and j in B for i, j in edges)
            exp += n*w*v
            moment2 += n*n*w*v
            gap += (n > 0)*w*v
    assert exp == sum(probs[i]*probs[j] for i, j in edges)
    assert gap*moment2 >= exp**2


if __name__ == "__main__":
    count = 0
    for p in ([1, 1, 1], [1, 2, 3], [0, 2, 1, 5], [9, 1, 2, 1], [8, 7, 8, 6]):
        for r in range(1, 4):
            vals = [Q(x, sum(p)) for x in p]
            check_collisions(vals, r)
            check_lists(vals, r)
            count += 1
    print("Exact collision, selection, coverage and edge moment checks:", count)
