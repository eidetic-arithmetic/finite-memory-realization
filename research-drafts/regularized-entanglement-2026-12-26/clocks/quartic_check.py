"""Finite exact checks for quartic.tex. Standard library only."""
from fractions import Fraction
from itertools import product, combinations
from collections import Counter


p = 7
alpha = 1-Fraction(p-1, p)**2
beta = 1-alpha


def rank(a):
    m = [list(row) for row in a]
    k = 0
    for j in range(len(m[0]) if m else 0):
        i = next((i for i in range(k, len(m)) if m[i][j] % p), None)
        if i is None:
            continue
        m[k], m[i] = m[i], m[k]
        for i in range(k+1, len(m)):
            m[i] = [(u*m[k][j]-v*m[i][j]) % p for u, v in zip(m[i], m[k])]
        k += 1
    return k


def sub(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def code(m):
    return [x+tuple(sum(i*j for i, j in zip(x, col)) % p for col in zip(*m))
            for x in product(range(p), repeat=len(m))]


def delta(m, z):
    k = len(m)
    return [[m[i][j]*(z[i]-z[j+k]) for j in range(k)] for i in range(k)]


def check(m):
    k = len(m)
    for i, row in enumerate(m):
        for j, other in enumerate(m):
            assert (sum(a*b for a, b in zip(row, other))+(i == j)) % p == 0
    for t in range(k//2, -1, -1):
        good = [(r, s, c)
                for r, s, c in product(combinations(range(k), t), repeat=3)
                if not set(r) & set(s) and rank(sub(m, r, c)) == t == rank(sub(m, s, c))]
        if good:
            break
    assert 9*t >= k
    words = code(m)
    for r, s, c in good:
        assert set(Counter(tuple(w[i] for i in r)+tuple(w[k+j] for j in c)
                           for w in words).values()) == {p**(k-2*t)}
        av = 0
        for bits in product(range(2), repeat=2*t):
            rows = [i for i, bit in zip(r, bits[:t]) if not bit]
            cols = [j for j, bit in zip(c, bits[t:]) if bit]
            q = rank(sub(m, rows, cols))
            av += alpha**bits.count(0)*beta**bits.count(1)*Fraction(1, p**q)
            for other in product(range(2), repeat=2*(k-t)):
                z, it = [None]*(2*k), iter(other)
                for i, bit in zip(r+tuple(k+j for j in c), bits):
                    z[i] = bit
                z = [next(it) if bit is None else bit for bit in z]
                assert rank(delta(m, z)) >= q
        assert av <= (1-alpha*beta*(1-Fraction(1, p)))**t
    print('length', 2*k, 'ordered triples of largest minors', len(good))
    if k == 2:
        l = set(words)
        count = 0
        for a, b in product(words, repeat=2):
            z = tuple(i*j % p for i, j in zip(a, b))
            n = sum(tuple(i*j % p for i, j in zip(z, w)) in l for w in words)
            assert n == p**(k-rank(delta(m, z)))
            count += n
        prob = Fraction(count, len(words)**3)
        assert prob <= (1-alpha*beta*(1-Fraction(1, p)))**t
        print('triple-product probability', prob)


def difference(x, steps):
    if not steps:
        return (x**4 + 2*x**3 + 3*x + 1) % p
    return (difference(x+steps[0], steps[1:])-difference(x, steps[1:])) % p


if __name__ == '__main__':
    for x, a, b, d, h in product(range(p), repeat=5):
        assert difference(x, (a, b, d, h)) == (24*a*b*d*h) % p
    check([[2, 3], [-3, 2]])
    check([[1, -1, -2, 0], [1, 1, 0, 2], [2, 0, 1, -1], [0, -2, 1, 1]])
