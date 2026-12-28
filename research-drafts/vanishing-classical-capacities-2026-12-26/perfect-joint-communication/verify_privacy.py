"""Exact cross-control frames, receiver sampling and erasure in Appendix H."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def phase(k):
    """zeta_12^k modulo X^4 - X^2 + 1 with integer coefficients."""
    k %= 12
    sign = 1 if k < 6 else -1
    k %= 6
    if k < 4:
        return tuple(sign*int(j == k) for j in range(4))
    return tuple(sign*(int(j == k-2)-int(j == k-4)) for j in range(4))


def columns(h, t):
    """Sparse preprocessing Kraus maps, including projection failure."""
    r = h//t
    for c in range(r):
        yield {i*r+c: i for i in range(t)}
    for j in range(t*r, h):
        yield {j: 0}


def modulated(h, t):
    """Basis inputs mapped to (coordinate, phase exponent) at ancilla zero."""
    for a, b in product(range(t), repeat=2):
        for F in columns(h, t):
            yield {j: (((i+a) % t)*(h//t), (12//t)*b*i) for j, i in F.items()}


def frame(h, t, u):
    def support(d):
        return {i*(h//d) for i in range(d)}
    overlap = len(support(t) & support(u))
    assert overlap > 0
    G = Counter()
    nonzero = 0
    for A, B in product(modulated(h, t), modulated(h, u)):
        R = [(i*h+j, q-p) for i, (a, p) in A.items()
             for j, (b, q) in B.items() if a == b]
        nonzero += bool(R)
        for (i, p), (j, q) in product(R, repeat=2):
            for k, c in enumerate(phase(p-q)):
                if c:
                    G[i, j, k] += c
    assert G == Counter({(i, i, 0): t*u*overlap for i in range(h*h)})
    return nonzero


def selections(j, k):
    """A crossing uses a different physical half for each receiver."""
    laws = [Counter() for _ in range(k)]
    count = 0
    for rows, cols in product(permutations(range(j), k), repeat=2):
        taken = set()
        for h, (r, c) in enumerate(zip(rows, cols, strict=True)):
            selected = {("A", r, a) for a in range(j)} | {("B", a, c) for a in range(j)}
            assert len(selected) == 2*j and taken.isdisjoint(selected)
            assert ("A", r, c) in selected and ("B", r, c) in selected
            taken.update(selected)
            laws[h][r, c] += 1
        count += 1
    expected = Counter({v: count//j**2 for v in product(range(j), repeat=2)})
    assert all(L == expected for L in laws)
    return count


def checks():
    count, pairs = 0, 0
    for h in range(1, 9):
        for t, u in product(range(1, min(h, 4)+1), repeat=2):
            count += frame(h, t, u)
            pairs += 1
        for j in (2, 4, 17, 103):
            xi = Fraction(1, 8*j*h**2)
            assert h**2*((1+xi)**j-1) < 1
    print(f"{pairs} exact frames from {count} nonzero cross products")
    total = sum(selections(j, k) for j in range(2, 6) for k in range(2, j+1))
    print(f"{total} ordered multi-receiver selections")

    # 0 = identity, 1 = half-erasure sent, 2 = half-erasure lost.
    for a in range(7):
        for v in range(9):
            p = Fraction(v, 16)
            q = (1-2*p, p, p)
            masks, mean = Counter(), 0
            for row in product(range(3), repeat=a):
                w = prod(q[x] for x in row)
                mean += row.count(0)*w
                masks[tuple(int(x == 2) for x in row)] += w
            assert mean == (1-2*p)*a
            for m, mass in masks.items():
                assert mass == p**sum(m)*(1-p)**(a-sum(m))
    print("All 63 erasure laws and mean private costs agree")


if __name__ == "__main__":
    checks()
