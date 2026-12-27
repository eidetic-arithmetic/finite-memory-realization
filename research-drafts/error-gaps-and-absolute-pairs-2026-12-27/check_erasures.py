"""Affine incidence, coefficient estimates, and restriction of actual books."""
from collections import Counter
from itertools import combinations, product
from math import comb, prod
from random import Random

from check_graph import powerset


def matrix(k, d):
    letters = tuple(product(range(k), repeat=d+1))
    rows = [tuple(k*int((a[-1]+b[-1]+sum(x*y for x, y in
                   zip(a[:-1], b[:-1], strict=True))) % k == 0)-1 for b in letters)
            for a in letters]
    n = len(letters)
    assert all(sum(row) == 0 for row in rows)
    assert all(sum(col) == 0 for col in zip(*rows, strict=True))
    for i, j in product(range(n), repeat=2):
        dot = sum(x*y for x, y in zip(rows[i], rows[j], strict=True))
        assert dot == n*(k*(i == j)-(i//k == j//k))
    return rows


def marg(book, s):
    return max(Counter(tuple(word[i] for i in s) for word in book).values())


def restriction(a, b, n, z):
    assert len(a)*len(b) > z**n
    removed = 0
    while True:
        for s in powerset(range(n)):
            ma, mb = marg(a, s), marg(b, s)
            if ma*mb*z**len(s) <= len(a)*len(b):
                continue

            def shrink(book):
                col = Counter(tuple(word[i] for i in s) for word in book).most_common(1)[0][0]
                return [tuple(word[i] for i in range(n) if i not in s) for word in book
                        if tuple(word[i] for i in s) == col]

            a, b = shrink(a), shrink(b)
            n -= len(s)
            assert n >= 1 and len(a)*len(b) > z**n
            removed += len(s)
            break
        else:
            return a, b, n, removed


def coefficients():
    rng = Random(66112043)
    cases = steps = 0
    k, n = 2, 4
    rows = matrix(k, 1)
    q = len(rows)
    words = tuple(product(range(q), repeat=n))
    for _ in range(64):
        z = 2
        a = rng.sample(words, rng.randrange(9, 35))
        b = rng.sample(words, rng.randrange(9, 35))
        # Concentrate both books on a predictable coordinate in most runs.
        if rng.randrange(4):
            for group in (a, b):
                for i, w in enumerate(group):
                    group[i] = (1 if rng.randrange(10) else 0,)+w[1:]
        a, b = list(set(a)), list(set(b))
        if len(a)*len(b) <= z**n:
            continue
        a, b, length, s = restriction(a, b, n, z)
        steps += s
        ca = [0]*(length+1)
        for positions in powerset(range(length)):
            h = len(positions)
            total = sum(prod(rows[u[j]][v[j]] for j in positions)
                        for u, v in product(a, b))
            ca[h] += total
            assert total**2 <= (q*k)**h*marg(a, positions)*marg(b, positions)*len(a)*len(b)
            cases += 1
        for t in (-3, -1, 0, 1, 2, 4):
            assert sum(value*t**j for j, value in enumerate(ca)) == sum(
                prod(1+t*rows[x][y] for x, y in zip(u, v, strict=True)) for u, v in product(a, b))
    assert steps > 0
    print("Coefficient bounds and removed coordinates", cases, steps)


def decoding():
    checked = 0
    n = 3
    words = tuple(product(range(2), repeat=n))
    for erased in ({(0, 0)}, {(0, 1), (1, 0)}):
        for clean in (False, True):
            books = list(powerset(words))[1:]
            for a, b in product(books, repeat=2):
                if len(a)*len(b) <= 2**n:
                    continue
                # A clean first output needs only second decoding.
                pair = []
                valid = True
                seen = [{}, {}]
                for u, v in product(a, b):
                    miss = [j for j in range(n) if (u[j], v[j]) not in erased]
                    pair.append(len(miss))
                    for i, word in enumerate((u, v)):
                        out = tuple(c if j in miss or (i == 0 and clean) else 2
                                    for j, c in enumerate(word))
                        if seen[i].setdefault(out, word) != word:
                            valid = False
                            break
                    if not valid:
                        break
                if valid:
                    for cut in range(1, n+1):
                        count = sum(h < cut for h in pair)
                        bound = sum(comb(n, j)*(2 if clean else 4)**j for j in range(cut))
                        assert count <= bound*(len(a) if clean else 1)
                        checked += 1
    assert checked
    print("Actual perfect books and output counts", checked)


if __name__ == "__main__":
    for base, dimension in ((2, 1), (2, 3), (3, 2), (5, 1), (7, 1)):
        matrix(base, dimension)
    print("Exact Gram matrices for five incidence tables")
    coefficients()
    decoding()
