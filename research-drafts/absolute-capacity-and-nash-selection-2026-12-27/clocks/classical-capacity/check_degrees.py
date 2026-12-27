"""Rational checks for price separation and decoding the degree constructions."""
from fractions import Fraction as F
from itertools import product
from math import isqrt, lcm
from random import Random


def dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def centers():
    rng = Random(490566)
    tests = 0
    for d in range(2, 7):
        for _ in range(6):
            prices = set()
            while len(prices) < 16:
                prices.add((F(1),) + tuple(F(rng.randint(1, 19), rng.randint(1, 11))
                                          for _ in range(d - 1)))
            prices = sorted(prices)
            scale = 2 ** 30
            l = lcm(*(x.denominator for w in prices for x in w))

            def approx(w):
                norm = isqrt(int(scale ** 2 * dot(w, w)))
                return [l * int(x * scale ** 2 / norm) for x in w]

            p = approx(prices[0])
            vectors = [tuple(a - z for a, z in zip(approx(w), p, strict=True))
                       for w in prices]
            for i, w in enumerate(prices):
                h = dot(w, vectors[i])
                assert h.denominator == 1 and (i == 0) == (h == 0)
                for j, v in enumerate(vectors):
                    if i == j:
                        continue
                    shift = F(1) if not j else 1 / sum(prices[j])
                    assert h > dot(w, v) + sum(w) * shift
                    tests += 1
    print("strict comparisons after rational centering", tests)


def accumulation():
    checks = 0
    for i, j in product(range(55), repeat=2):
        a, b = F(1, 2 ** (i + 2)), F(1, 2 ** (j + 2))
        value = -2 * b - b ** 2 + (1 + a) * 2 * b
        if i == j:
            assert value == a ** 2
        else:
            assert value <= 3 * a ** 2 / 4
        checks += 1
    print("separation at accumulating prices", checks)


def dense():
    rng = Random(7656734)
    comparisons = recovered = 0
    for d in range(1, 5):
        points = set()
        while len(points) < 80:
            points.add(tuple(F(rng.randint(1, 50), rng.randint(1, 40)) for _ in range(d)))
        points = sorted(points)
        rng.shuffle(points)
        for j, center in enumerate(points[:40]):
            bits = [rng.randrange(2) for _ in range(36)]
            coeff = []
            for n in range(36):
                distances = [max(abs(a - b) for a, b in zip(q, center, strict=True))
                             for q in points]
                r = F(1)
                while any(t != j and distances[t] <= r for t in range(j + n + 1)):
                    r /= 2
                for t in range(len(points)):
                    if t != j and distances[t] <= r:
                        assert j + n < t
                    comparisons += 1
                c = r ** (j + n + 2) / 2 ** (j + n + 5)
                coeff.append(min(c, coeff[-1] / 4) if coeff else c)
            residual = dot(bits, coeff)
            for i, c in enumerate(coeff):
                assert sum(coeff[i + 1:]) <= c / 3
                bit = int(residual > c / 2)
                assert bit == bits[i]
                residual -= bit * c
                recovered += 1
            assert residual == 0
    print("cube comparisons, exact row bits", comparisons, recovered)


if __name__ == "__main__":
    centers()
    accumulation()
    dense()
