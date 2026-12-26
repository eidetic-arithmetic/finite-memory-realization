"""Exact checks for compression.tex using Python 3.10+."""
from collections import Counter
from itertools import permutations, product
from math import comb
from random import Random

FIELD = 7


def compose(a, b):
    return tuple(a[i] for i in b)


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def length(p):
    unused = set(range(len(p)))
    cycles = 0
    while unused:
        i = next(iter(unused))
        cycles += 1
        while i in unused:
            unused.remove(i)
            i = p[i]
    return len(p) - cycles


def rank(rows):
    pivots = {}
    for row in rows:
        for i, old in pivots.items():
            if row[i]:
                row = [(x-row[i]*v) % FIELD for x, v in zip(row, old)]
        if any(row):
            i = next(j for j, x in enumerate(row) if x)
            factor = pow(row[i], -1, FIELD)
            pivots[i] = [x*factor % FIELD for x in row]
    return len(pivots)


def stats(perms, matrix):
    a, b, c, e = matrix
    p, q, v, w = perms
    k = len(p)
    g = tuple(range(1, k)) + (0,)
    T = length(p) + length(q) + length(compose(g, v)) + length(compose(g, w))
    ip, iq, iv, iw = map(inverse, perms)
    rows = []
    for i in range(k):
        for left, right, j in ((a, b, iv[i]), (c, e, iw[i])):
            row = [0]*(2*k)
            row[ip[i]] += left
            row[iq[i]+k] += right
            row[j] -= left
            row[j+k] -= right
            rows.append([value % FIELD for value in row])
    r = rank(rows)
    s = r + T - 2*(k-1)
    t = length(p) + length(compose(g, p)) - (k-1)
    assert s >= 0 and 0 <= 2*t <= s+3*r
    assert length(compose(ip, q)) <= 2*r
    assert max(length(compose(ip, v)), length(compose(ip, w))) <= r
    return r, T, s


def direct_check(perms, matrix):
    p, q, v, w = perms
    r, T, _ = stats(perms, matrix)
    k = len(p)
    a, b, c, e = matrix
    count = 0
    for labels in product(range(FIELD), repeat=2*k):
        x, y = labels[:k], labels[k:]
        xx = [x[p.index(i)] for i in range(k)]
        yy = [y[q.index(i)] for i in range(k)]
        count += all((a*(xx[v[i]]-x[i])+b*(yy[v[i]]-y[i])) % FIELD == 0 and
                     (c*(xx[w[i]]-x[i])+e*(yy[w[i]]-y[i])) % FIELD == 0
                     for i in range(k))
    assert count == FIELD**(2*k-r)
    count = 0
    for labels in product(range(2), repeat=4*k):
        count += all(labels[i] == labels[p[i]] and
                     labels[k+i] == labels[k+q[i]] and
                     labels[2*k+i] == labels[2*k+(1+v[i]) % k] and
                     labels[3*k+i] == labels[3*k+(1+w[i]) % k]
                     for i in range(k))
    assert count == 2**(4*k-T)


def test():
    rng = Random(1775)
    for matrix in [(1, 1, 1, -1), (2, -1, 1, -1), (1, 2, 3, 5)]:
        for k in range(1, 5):
            group = list(permutations(range(k)))
            hist = Counter()
            samples = product(group, repeat=4) if k <= 3 else (
                tuple(rng.choices(group, k=4)) for _ in range(5000))
            for perms in samples:
                r, _, s = stats(perms, matrix)
                hist[r, s] += 1
                if k <= 2:
                    direct_check(perms, matrix)
            if k <= 3:
                assert hist[0, 0] == comb(2*k, k)//(k+1)
            print("matrix", matrix, "order", k, "tuples", hist.total())
    for k in range(1, 9):
        gamma = tuple(range(1, k)) + (0,)
        hist = Counter(length(p)+length(compose(gamma, p))-(k-1)
                       for p in permutations(range(k)))
        assert hist[0] == comb(2*k, k)//(k+1)
        assert all(t >= 0 and t % 2 == 0 for t in hist)
        assert all(n <= 4**k*k**(7*t) for t, n in hist.items())
    print("Permutation lengths through order eight verified.")


if __name__ == "__main__":
    test()
