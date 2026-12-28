"""Finite checks of Appendix J. Only integers and rational numbers are used."""
from collections import Counter
from itertools import product
from fractions import Fraction
from math import comb


def reg(b, m):
    return list(product(range(b), repeat=m))


def slots(j, a, f):
    return tuple((u, v) if bit else (v, u) for u, v, bit in zip(a, f, j))


def insertion(b, m):
    # Each branch has amplitude b^(-m/2). Suppress the common factor.
    alphabet = reg(2, m)
    shield = reg(b, m)
    maps = {(j, a): {slots(j, a, f): f for f in shield}
            for j in alphabet for a in shield}
    for i in alphabet:
        env = Counter(t for a in shield for t in maps[i, a])
        assert len(env) == b**(2*m) and set(env.values()) == {1}
    count = 0
    for (i, a), (j, c) in product(maps, repeat=2):
        x, y = maps[i, a], maps[j, c]
        actual = {(x[t], y[t]) for t in x.keys() & y.keys()}
        allowed = []
        for u, v, h, k in zip(i, j, a, c):
            if u == v:
                allowed.append([(f, f) for f in range(b)] if h == k else [])
            else:
                allowed.append([(k, h)])
        assert actual == {tuple(zip(*pairs)) for pairs in product(*allowed)}
        count += 1
    return count


def isolate(L):
    digits = reg(2, (L-1).bit_length())[:L]
    count = 0
    for i, k, l in product(range(L), repeat=3):
        j = (i+k-l) % L
        x = slots(digits[i], [1]*len(digits[i]), [0]*len(digits[i]))
        y = slots(digits[j], [2]*len(digits[j]), [0]*len(digits[j]))
        survivors = []
        for r in range(L):
            s = (r+k-l) % L
            if all(u[h] == v[t] for u, v, h, t in zip(x, y, digits[r], digits[s])):
                survivors.append((r, s))
        assert survivors == [(i, j)]
        count += 1
    return count


def colors(L, n, k):
    words = reg(L, n)
    coloring = {}
    for x in words:
        blocked = {c for y, c in coloring.items()
                   if sum(a != b for a, b in zip(x, y)) <= k}
        coloring[x] = next(c for c in range(len(blocked)+1) if c not in blocked)
    assert max(coloring.values()) + 1 <= sum(
        comb(n, h) * (L-1)**h for h in range(k+1))
    for x, y in product(words, repeat=2):
        if x != y and coloring[x] == coloring[y]:
            assert sum(a != b for a, b in zip(x, y)) > k
    return len(words)


def masked_purity(L, n, b):
    # Unnormalized branch amplitudes, general (real) entangled input
    # represented by its coefficient matrix [label string, shield string].
    m = (L-1).bit_length()
    code = reg(2, m)[:L]
    label = reg(L, n)
    shield = reg(b, m*n)
    def bits(j):
        return sum((code[t] for t in j), ())
    psi = {(j, a): ((23*r + 11*r*r + 13*(r//5)) % 31)-15
           for r, (j, a) in enumerate(product(label, shield))}
    norm = sum(x*x for x in psi.values())
    vectors = {}
    for (j, a), value in psi.items():
        for f in shield:
            e = slots(bits(j), a, f)
            vectors.setdefault(e, {})[j, f] = value
    out = Counter()
    for values in vectors.values():
        for ((i, f), x), ((j, g), y) in product(values.items(), repeat=2):
            diff = tuple((u-v) % L for u, v in zip(i, j))
            out[diff, f, g] += x*y
    scale = norm * len(shield)
    assert sum(out[(0,)*n, f, f] for f in shield) == scale
    # Each entry is repeated L^n times after averaging the shifts.
    purity = Fraction(len(shield)*sum(v*v for v in out.values()), scale**2)
    assert 1 <= purity <= (1 + Fraction(L-1, b))**n


if __name__ == "__main__":
    print("Insertion matrix units", sum(insertion(b, m)
          for b, m in [(3, 1), (3, 2), (2, 3)]))
    print("Isolated Kraus pairs", sum(isolate(L) for L in range(2, 17)))
    print("Colored words", sum(colors(L, n, k)
          for L, n, k in [(2, 8, 3), (3, 5, 2), (4, 4, 1), (5, 3, 1)]))
    for params in [(2, 2, 3), (3, 1, 3), (2, 3, 3), (3, 2, 2), (4, 2, 2)]:
        masked_purity(*params)
    print("Five exact masked purities, including entangled inputs")
