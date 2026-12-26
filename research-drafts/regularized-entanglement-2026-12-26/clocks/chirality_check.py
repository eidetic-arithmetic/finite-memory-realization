"""Exact checks for chirality.tex. Run with Python 3.10 or later."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod
from random import Random


def dot(left, right):
    return sum(entry * right.get(key, 0) for key, entry in left.items())


def profile(p, q):
    l = min(p, q)
    return {
        j: max(s for s in range(1, l + 1)
               if (p - s + 1) * (q - s + 1) >= j * (p + q - j))
        for j in range(1, l + 1)
    }


def basis(p, q):
    """Orthogonal, unnormalized rational bases of the E_j."""
    s = profile(p, q)
    E = {j: [] for j in s}
    for u in range(p + q - 1):
        indices = [(a, u - a) for a in range(p) if 0 <= u - a < q]
        powers, vectors = [], []
        for k in range(len(indices)):
            w = {(a, b): Fraction(a ** k) for a, b in indices}
            v = w.copy()
            for x in vectors:
                ratio = dot(x, w) / dot(x, x)
                for key in x:
                    v[key] -= ratio * x[key]
            v = {key: z for key, z in v.items() if z}
            assert len(v) >= k + 1 and dot(v, w) > 0
            assert all(dot(v, x) == 0 for x in powers + vectors)
            powers.append(w)
            vectors.append(v)
            E[k + 1].append(v)
    order = [j for j in E for _ in E[j]]
    assert len(order) == p * q
    for j in E:
        assert len(E[j]) == p + q - 2 * j + 1
        end = j * (p + q - j)
        assert sum(k <= j for k in order) == end
        assert min(order[-end:]) >= s[j]
        assert (p - s[j]) * (q - s[j]) < end
    return E


def budgets(p, q, n):
    s = profile(p, q)

    @cache
    def recursive(length, budget):
        if length == 0:
            return 1
        return min(s[j] * recursive(length - 1, budget // j)
                   for j in s if j <= budget)

    value = {}
    for grades in product(s, repeat=n):
        r = prod(grades)
        cost = prod(s[j] for j in grades)
        value[r] = min(cost, value.get(r, cost))
    best = min(p, q) ** n
    for r in range(1, best + 1):
        best = min(best, value.get(r, best))
        assert best == recursive(n, r)
        if p == q == 4:
            assert best == 2 ** max(0, n - r.bit_length() + 1)


def test_minor(E, s, n, output, rng):
    """Mix terms sharing the leading antidiagonal, allowing cancellations."""
    sums = [rng.randint(2, 4) for _ in range(n)]
    h = tuple(min(u + 1, 7 - u) for u in sums)
    choices = {j: [[v for v in E[j] if sum(next(iter(v))) == u]
                   for u in sums] for j in E}
    budget = rng.randrange(1, prod(h))
    if output:
        grades = [a for a in product(E, repeat=n) if prod(a) <= budget]
        bound = min(prod(s[j] for j in a) for a in grades)
        grades = [tuple(s[j] for j in a) for a in grades]
    else:
        grades = [a for a in product(E, repeat=n) if prod(a) > budget]
        bound = budget + 1
    grades = [a for a in grades if all(j <= x for j, x in zip(a, h))]
    if not grades:
        return 0
    data = defaultdict(Fraction)
    for i in range(10):
        a = rng.choice(grades)
        if i < 7:
            terms = [choices[j][k][0] for k, j in enumerate(a)]
        else:
            terms = [rng.choice(E[j]) for j in a]
        scalar = rng.choice((-2, -1, 1, 2))
        for pairs in product(*(term.items() for term in terms)):
            rows, cols = zip(*(key for key, _ in pairs))
            data[rows, cols] += scalar * prod(z for _, z in pairs)
    data = {key: z for key, z in data.items() if z}
    if not data:
        return 0

    def diagonal(index):
        return tuple(a + b for a, b in zip(*index))

    u = max(map(diagonal, data))
    minor = sorted(index for index in data if diagonal(index) == u)
    assert len(minor) >= bound
    for j, (row, _) in enumerate(minor):
        for _, col in minor[:j]:
            assert (row, col) not in data and diagonal((row, col)) > u
    return 1


def main():
    for p, q in product(range(1, 9), repeat=2):
        basis(p, q)
        budgets(p, q, 4)
    budgets(4, 4, 6)
    E, s = basis(4, 4), profile(4, 4)
    rng = Random(8808)
    trials = sum(test_minor(E, s, n, output, rng)
                 for output, n in product((False, True), (2, 3))
                 for _ in range(50))
    assert trials >= 180
    print(f"64 rectangular filtrations, 65 budget profiles, "
          f"{trials} nonzero triangular minors verified.")


if __name__ == "__main__":
    main()
