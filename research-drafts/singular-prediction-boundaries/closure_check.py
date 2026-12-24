"""Exact certificates for the local obstruction, phase reset and binary code."""
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from itertools import product

ZERO = (0, 0, 0, 0, 0)
X = [tuple(int(i == j) for i in range(5)) for j in range(5)]


def plus(u, v):
    return tuple(a+b for a, b in zip(u, v))


def times(k, u):
    return tuple(k*a for a in u)


def rank(rows):
    basis = {}
    for r in rows:
        row = list(map(F, r))
        for j in range(len(row)):
            if row[j]:
                if j not in basis:
                    basis[j] = [x/row[j] for x in row]
                    break
                row = [a-row[j]*b for a, b in zip(row, basis[j])]
    return len(basis)


def cube():
    pts = list(product((-1, 1), repeat=3))
    signs = [a*b*c for a, b, c in pts]
    q = [1+a+b+c+a*b+a*c+b*c for a, b, c in pts]
    assert q == [-v for v in signs[:-1]]+[7]
    cols = [[1]*8, *map(list, zip(*pts))]
    cols += [[a*b for a, b in zip(cols[i], cols[j])]
             for i in range(1, 4) for j in range(1, i)]
    assert rank(cols) == 7
    assert all(sum(x*y for x, y in zip(col, signs)) == 0 for col in cols)

    def functional(u, v):
        return sum(a*b for a, b in zip(u[:-1], v[:-1]))-F(u[-1]*v[-1], 7)

    # The square of any quadratic at the last vertex divided by 7
    # is bounded by the sum on the seven others by Cauchy-Schwarz.
    assert all(functional(q, col) == 0 for col in cols)
    assert functional(cols[0], cols[0]) == F(48, 7)
    assert rank([[functional(u, v) for v in cols[:4]] for u in cols[:4]]) == 4
    assert 3*F(1, 32)+3*(F(2, 32)+F(1, 32**2)) < F(1, 2)
    print("Seven-dimensional evaluations, null vector Q, rank four on linear forms.")


def supports():
    q = [times(2, X[3])] + [plus(X[i], X[j]) for i in range(4) for j in range(i)]
    exps = {plus(a, b) for a in q for b in q}
    for a in X:
        exps.add(times(4, a))
    exps.add((0, 0, 0, 4, 1))
    for i in range(3):
        assert plus(times(2, X[i]), times(2, X[3])) in exps
    return {k for e in exps for k in product(*(range(-v, v+1, 2) for v in e))}


def phase():
    freqs = supports()
    a = (1, 3, 9, 8, 1)
    assert {k for k in freqs if sum(x*y for x, y in zip(a, k)) % 30 == 0} == {ZERO}
    assert len(freqs) == 203
    # Five primitive rotations at pairwise distinct prime norms.
    primes = [x*x+y*y for x, y in [(2, 1), (3, 2), (4, 1), (5, 2), (6, 1)]]
    assert primes == [5, 13, 17, 29, 37]
    assert all(p % d for p in primes for d in range(2, p))
    print(f"{len(freqs)} frequencies, rank <= {len(freqs)+2}, cyclic reset of size 30.")


def code():
    # 0001 v 1, with |v|=6 and no internal 000.
    words = ['0001'+''.join(b)+'1' for b in product('01', repeat=6)
             if '000' not in ''.join(b)]
    assert len(words) == 44
    assert not any(a[i:] == b[:-i] for a, b in product(words, repeat=2)
                   for i in range(1, 11))
    print(f"{len(words)} non-overlapping length-eleven codewords, using the first 36.")


@lru_cache(maxsize=None)
def joint(starts):
    # Interleaved biased adjacent XORs. Independent seeds have P(1)=1/3.
    sites = sorted(set(starts) | {i+5 for i in starts})
    law = Counter()
    for a in product((0, 1), repeat=len(sites)):
        seed = dict(zip(sites, a))
        weight = F(2**a.count(0), 3**len(sites))
        law[tuple(seed[t] ^ seed[t+5] for t in starts)] += weight
    assert sum(law.values()) == 1
    return law


def partial_words():
    # Independently enumerate replacement and the density, including
    # assignments with correlated labels on two partly observed words.
    words = ("00101", "00111")
    seen = set()
    for n in range(1, 9):
        direct, average = Counter(), Counter()
        for bits in product("01", repeat=n+8):
            x = "".join(bits)
            starts = tuple(i for i in range(n+4) if x[i:i+5] in words)
            law = joint(starts)
            old = tuple(words.index(x[i:i+5]) for i in starts)
            if starts:
                for labels, prob in law.items():
                    y = x
                    for i, a in zip(starts, labels):
                        y = y[:i]+words[a]+y[i+5:]
                    direct[y[4:4+n]] += prob
                average[x[4:4+n]] += 2**len(starts)*law[old]
                seen.add((len(starts), starts[0] < 4, starts[-1]+5 > n+4))
            else:
                direct[x[4:4+n]] += 1
                average[x[4:4+n]] += 1
        assert direct == average and len(direct) == 2**n
        assert sum(direct.values()) == 2**(n+8)
    assert {(1, True, True), (2, True, True)} <= seen
    print("All 510 partial-word probabilities agree in the two-label code.")


if __name__ == "__main__":
    cube()
    phase()
    code()
    partial_words()
