#!/usr/bin/env python3
"""Exact finite checks for colored-selection.tex. Python 3, standard library.

These are algebraic test data. They do not purport to compute a noncomputable
endpoint, enumerate valid tickets, or certify the infinite-dimensional searches.
"""
from fractions import Fraction as F
from itertools import product

B, D, delta = F(1, 5), F(1, 3), F(1, 128)
a = (F(1, 8), F(2, 5), F(1, 3), F(1, 2))
pi = (F(1, 3),) * 3
mat = ((1, -5, 4), (4, 1, -5), (-5, 4, 1))


def dot(x, y):
    return sum(i*j for i, j in zip(x, y, strict=True))


def mix(x, y, t):
    return tuple((1-t)*i+t*j for i, j in zip(x, y, strict=True))


def basis(n, k):
    return tuple(F(j == k) for j in range(n))


def cyclic(p, q):
    return B * sum(x * dot(r, q) for x, r in zip(p, mat, strict=True))


r0 = dot(a, a) + B
row = (*a, r0, *a[1:], D, *pi[:2])
col = (*a, r0, D, *pi[:2])
row_trial = (*a, r0-B, *a[1:], 0, *pi[:2])
col_trial = (*a, r0-B, 0, *pi[:2])


def base(m, n):
    X, r, f, d = m[:4], m[4], m[5:8], m[8]
    Y, s, h = n[:4], n[4], n[5]
    p = (*m[9:11], 1-sum(m[9:11]))
    q = (*n[6:8], 1-sum(n[6:8]))
    w, v = X[0], Y[0]
    return (cyclic(p, q)-r-s+2*dot(X, Y)+B*h/D,
            cyclic(q, p)-r-s-2*w+(B+2*a[0])*d/D
            + 2*(w+1-d/D)*v+2*dot(f, Y[1:]))


def extra(coeff, penalty):
    x, y, z = coeff
    return B+delta**2*x, delta**2*y, delta**2*z, delta**2*penalty


def utility(m, n):
    u, v = base(m, n)
    off = dot(m[11:14], n[8:11])
    return u+off, v+off-m[14]*n[8]


def normal(t, height):
    return (-height, 2*t, -1), 0


def test_ticket(c, radius, j):
    scale = F(1, 2**(j+1))
    return (scale*(radius**2-c**2), 2*scale*c, -scale), 2


rows = [normal(0, 1), normal(0, 2), normal(1, 2), ((0, 0, 0), 2),
        normal(F(1, 4), F(1, 16)), normal(F(3, 4), F(9, 16)),
        ((0, F(1, 2), -1), 2), test_ticket(F(3, 4), F(1, 8), 3),
        ((2, -2, 2), 2)]
cols = [(1, z, z*z) for z in (0, F(1, 2), 1, F(1, 4), F(3, 4))]
cols += [(1, F(1, 3), F(1, 3)), (1, 1, 0)]
m0, n0 = row+(0,)*4, col+(0,)*3
m1 = tuple(F(i+1, 20) for i in range(11))+(0,)*4
n1 = tuple(F(9-i, 15) for i in range(8))+(0,)*3


def simulate(signs, action, coeff, penalty, b):
    pure = basis(3, action)
    m, n = list(row), list(col)
    m[1] += delta*dot(signs, coeff)
    m[5] += delta*(dot(signs, coeff)-penalty*signs[0])
    n[1] += delta*dot(signs, b)/2
    m[9:], n[6:] = pure[:2], pure[:2]
    return tuple(m), tuple(n)


def rank(matrix):
    a = [list(map(F, r)) for r in matrix]
    k = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(k, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        for i in range(k+1, len(a)):
            if a[i][j]:
                scale = a[i][j]/a[k][j]
                a[i] = [x-scale*y for x, y in zip(a[i], a[k], strict=True)]
        k += 1
    return k


def probe_rank(dim, evaluate):
    origin = evaluate((0,)*dim)
    return rank([[x-y for x, y in zip(evaluate(basis(dim, j)), origin, strict=True)]
                 for j in range(dim)])


def checks():
    assert base(row, col) == (-B, -B)
    assert base(row_trial, col)[0] == base(row, col_trial)[1] == 0
    seeds = list(product(product((-1, 1), repeat=3), range(3)))
    for (coeff, penalty), b in product(rows, cols):
        rec_m, rec_n = row+extra(coeff, penalty), col+b
        scores = dot(coeff, b), dot(coeff, b)-penalty
        assert utility(rec_m, rec_n) == tuple(delta**2*s for s in scores)
        for t in (0, F(2, 5), 1):
            n, m = mix(n1, rec_n, t), mix(m1, rec_m, t)
            gains = (utility(row_trial+(0,)*4, n)[0]-utility(rec_m, n)[0],
                     utility(m, col_trial+(0,)*3)[1]-utility(m, rec_n)[1])
            assert gains == tuple(B*(1-t)-delta**2*t*s for s in scores)
        # One common finite law, including the mixed base/recommendation terms.
        alpha, beta = F(2, 7), F(4, 5)
        values = []
        for signs, act in seeds:
            m, n = simulate(signs, act, coeff, penalty, b)
            values.append(base(mix(m1[:11], m, alpha), mix(n1[:8], n, beta)))
        mean = tuple(sum(v)/len(seeds) for v in zip(*values, strict=True))
        assert mean == utility(mix(m1, rec_m, alpha), mix(n1, rec_n, beta))
    for b in cols[:-1]:
        for coeff, penalty in rows[:-1]:
            assert dot(coeff, b)-penalty <= 0
            if penalty:
                assert dot(coeff, b)-penalty < 0
        _, z, k = b
        coeff, _ = rows[7]
        assert dot(coeff, b) == (F(1, 64)-(z-F(3, 4))**2-(k-z*z))/16
    assert dot(rows[6][0], cols[3]) > 0 > dot(rows[6][0], cols[4])
    # Affine probes from the full-dimensional base span and the local lists.
    ms = [m0]+[basis(11, j)+(0,)*4 for j in range(11)]+[(0,)*15]
    ns = [n0]+[basis(8, j)+(0,)*3 for j in range(8)]+[(0,)*11]
    ms += [row+extra(*r) for r in rows[:4]]
    ns += [col+b for b in cols[:3]]
    assert probe_rank(15, lambda m: [u for n in ns for u in utility(m, n)]) == 15
    assert probe_rank(11, lambda n: [u for m in ms for u in utility(m, n)]) == 11
    print("Passed: 63 pairs, 24 shared seeds, 189 gain pairs, challenges, ranks 15/11.")


if __name__ == "__main__":
    checks()
