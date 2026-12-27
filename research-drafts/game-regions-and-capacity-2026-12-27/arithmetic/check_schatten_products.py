"""Exact checks for the finite steps of schatten-products.tex."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def tensor(factors):
    return tuple(prod(entries) for entries in product(*factors))


def directions():
    rank = 4
    points = [tuple(int(i == j) for j in range(1, rank+1)) for i in range(rank+1)]
    pairs = [(tuple(y-x for x, y in zip(u, v)), t)
             for (u, v), t in zip(combinations(points, 2),
                                  [F(1, 3), F(1, 2), F(1), F(2), F(3)] * 2)]
    count = 0
    for m in [1, 2, 3]:
        R = rank**m
        seen = set()
        for edges in product(pairs, repeat=m):
            u = tensor([pair[0] for pair in edges])
            assert u not in seen and tuple(-x for x in u) not in seen
            assert max(abs(x) for x in u) == 1
            length = prod(pair[1] for pair in edges)
            assert F(1, R) <= length <= R
            seen.add(u)
        assert sum(sum(x*x for x in u) == 1 for u in seen) == R
        count += len(seen)
    return count


def replacement():
    # Scalar p=2 example with exactly separated second moments.
    mu = [(F(1, 2), 0), (0, F(1, 2))]
    nu = [(1, 1), (1, -1)]
    count = 0
    for m in range(1, 6):
        coeff = [((j**3+3*j+7) % 17)-8 for j in range(2**m)]
        values = []
        for k in range(m+1):
            terms = [sum(x*a for x, a in zip(tensor(word), coeff))**2
                     for word in product(*([nu]*k + [mu]*(m-k)))]
            values.append(F(sum(terms), len(terms)))
        assert values[0] > 0
        for x, y in zip(values, values[1:]):
            assert y == 8*x
            count += 1
    return count


def secants():
    sizes = [16, 32, 64, 256, 512, 1024, 2048]
    for R in sizes:
        h, b, s, t = (F(1, R**j) for j in (40, 9, 30, 2))
        assert (s/h).denominator == (t/h).denominator == 1
        assert R**5*s/b**2 <= F(1, R**7)
        assert 2*R**3*(b+h)/t <= F(1, 2*R)
        assert (1-2*t)**R >= F(1, 2)
        if R >= 512:
            assert (2*R**40+1).bit_length()*R <= R**2
    return len(sizes)


if __name__ == "__main__":
    print(directions(), "directions,", replacement(), "slot replacements,",
          secants(), "grid scales checked.")
