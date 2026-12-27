"""Exact finite tests of unicast.tex, including the noisy prediction identity."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product


def signs(n):
    return tuple(product((-1, 1), repeat=n))


def masks(n):
    return tuple(product((0, 1), repeat=n))


def noisy_predictions():
    gamma = Q(1, 2)
    n = 2
    terms = 0
    for coeff in range(1, 5):
        law = {}
        for x, y, flip in product(signs(n), repeat=3):
            raw = (1 + coeff*(x[0] == y[1])
                   + (x[1]*x[0] == y[0]) + 2*(y[0] != y[1]))
            v = tuple(a*b for a, b in zip(flip, y))
            law[x, y, v] = raw * 3**flip.count(1)
        for s, t in product(masks(n), repeat=2):
            groups = defaultdict(list)
            for (x, y, v), count in law.items():
                obs = tuple(a*b for a, b in zip(x+v, s+t))
                groups[obs].append((x, y, v, count))
            for rows in groups.values():
                weight = sum(d for x, y, v, d in rows)
                for i, j in product(range(n), repeat=2):
                    if s[i] or t[j]:
                        continue
                    a = Q(sum(d*x[i] for x, y, v, d in rows), weight)
                    b = Q(sum(d*y[j] for x, y, v, d in rows), weight)
                    cov = Q(sum(d*x[i]*y[j] for x, y, v, d in rows), weight)-a*b
                    score = Q(0)
                    for seen in (-1, 1):
                        w = sum(d for x, y, v, d in rows if v[j] == seen)
                        mean = Q(sum(d*x[i] for x, y, v, d in rows if v[j] == seen), w)
                        score += Q(w, weight)*mean**2
                    assert score-a*a == gamma**2*cov**2/(1-gamma**2*b*b)
                    terms += 1
    print("binary conditional-variance increments:", terms)


def fourth_moments():
    vectors = [(Q(3, 5), Q(4, 5)), (Q(1, 2),)*4,
               (Q(2, 3), Q(2, 3), Q(1, 3)), (Q(1),)]
    for row in vectors:
        vals = [sum(a*b for a, b in zip(row, x)) for x in signs(len(row))]
        assert sum(v*v for v in vals) == len(vals)
        assert sum(v**4 for v in vals) == len(vals)*(3-2*sum(x**4 for x in row))
        assert sum(v**6 for v in vals) <= 15*len(vals)
    print("unit vectors with exact fourth moments:", len(vectors))


def pairing():
    n = 4
    count = 0
    for p, q in product(permutations(range(n)), repeat=2):
        differences = sum(i != j for i, j in zip(p, q))
        matches = sum(sum(z[i] != z[j] for i, j in zip(p, q)) for z in signs(n))
        assert matches == differences*2**(n-1)
        count += 1
    print("pairs of matchings:", count)


if __name__ == "__main__":
    noisy_predictions()
    fourth_moments()
    pairing()
