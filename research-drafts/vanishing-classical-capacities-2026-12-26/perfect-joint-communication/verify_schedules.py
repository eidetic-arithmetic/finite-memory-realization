"""Exact checks for the two schedules in Theorem 7.2. No packages."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


@lru_cache(None)
def mul(n, x, y):
    poly = {2: 0b111, 4: 0b10011, 8: 0x11b}[n]
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if (x >> n) & 1:
            x ^= poly
        y >>= 1
    return z


def field(n):
    M = 2 ** n
    inverses = [next(b for b in range(1, M) if mul(n, a, b) == 1)
              for a in range(1, M)]
    assert sorted(inverses) == list(range(1, M))
    return [0] + inverses


def subfield(n, t):
    small = [x for x in range(2 ** n) if power(n, x, t) == x]
    assert len(small) == t
    for a, b in product(small, repeat=2):
        assert (a ^ b) in small and mul(n, a, b) in small
    return small


def power(n, x, e):
    y = 1
    for _ in range(e):
        y = mul(n, x, y)
    return y


def partitions(n):
    """All directions and cosets of U over its square-root field."""
    t = 2 ** (n // 2)
    small = subfield(n, t)
    U = range(t*t)
    lines = {tuple(sorted(mul(n, a, b) for b in small)) for a in U if a}
    assert len(lines) == t+1
    cosets = []
    seen = set()
    for line in sorted(lines):
        classes = {tuple(sorted(x ^ a for a in line)) for x in U}
        assert len(classes) == t
        assert sorted(a for C in classes for a in C) == list(U)
        for C in classes:
            for key in combinations(C, 2):
                assert key not in seen
                seen.add(key)
        cosets.append(sorted(classes))
    assert len(seen) == t*t*(t*t-1)//2
    return cosets


def geometry(n, K, d):
    """Check every small column up to translations in V and E."""
    t = 2 ** (n // 2)
    U = range(t*t)
    assert K == t
    inv = field(n)
    lines = partitions(n)
    W = list(product(range(1, t*t, 2), U, U))
    late = [(1,x,mul(n,x,x)) for x in range(K*d+1)]
    assert set(late) <= set(W)
    assert len(late) == K*d+1
    vecmul = lambda w, a: tuple(mul(n, c, a) for c in w)
    add = lambda v,w: tuple(x ^ y for x,y in zip(v,w))
    tests = 0
    for L in lines:
        for C in L:
            for u, v in combinations(range(t), 2):
                a, b = C[u], C[v]
                differences = set()
                for w in W:
                    dc = vecmul(w, a ^ b)
                    for e in range(t):
                        # Use the order-t field for E.
                        dz = mul(2, e, u ^ v) if t == 4 else e * (u ^ v)
                        assert (dc, dz) not in differences
                        differences.add((dc, dz))
                        # A target offset is in U, so it cannot change this first coordinate.
                        assert mul(n, dc[0], inv[a ^ b]) & 1
                        tests += 1
                assert len(differences) == len(W)*t
    # Normalise one vertex to a, c=0 and z=0. Every other endpoint
    # touching it is enumerated. A second setting in a common part has
    # a distinct slope coordinate, so a change in z alone cannot work.
    pairs = 0
    for C in lines[0]:
        for a in C:
            touches = [(b,vecmul(w, a ^ b),w) for w in late for b in C if b != a]
            for (b, x, w), (c, y, v) in combinations(touches, 2):
                rel = (b != c and vecmul(add(x,y),inv[b ^ c]) in late)
                assert rel == (w == v)
                pairs += 1
    for a, b, c in combinations(late, 3):
        # Determinant of (1,x,x^2) rows inside U.
        assert mul(n, a[1] ^ b[1], a[2] ^ c[2]) != mul(n, a[1] ^ c[1], a[2] ^ b[2])
    print(f"t={t}: {tests} line differences and {pairs} pairs of neighbours passed.")


def complete_plane():
    """Use the full F_256 with subfield F_4, K=2, d=1, b=3."""
    q = 256
    K, b, d = 2, 3, 1
    U = subfield(8, 4)
    inv = field(8)
    # Coordinates relative to 1, x, x^2, x^3 over U.
    coords = {}
    for a, c, e, v in product(U, repeat=4):
        x = a ^ mul(8,c,2) ^ mul(8,e,4) ^ mul(8,v,8)
        assert x not in coords
        coords[x] = (a, c, e, v)
    assert set(coords) == set(range(q))
    V = [x for x in coords if coords[x][0] == 0]
    pi = lambda x: coords[x][1]
    H = {1, U[2]}
    big = [x for x in coords if pi(x) not in H][:2*b-d+1]
    late = [2 ^ mul(8,4,x) ^ mul(8,8,mul(8,x,x)) for x in U[:K*d+1]]
    other = [w for w in V if pi(w) in H and w not in late][:K*(2*b-d)]
    small = late+other
    assert len(set(big)) == 2*b-d+1 and len(set(small)) == 2*b*K+1
    seen = set()
    hit = [defaultdict(int) for _ in big]
    # For this instance e=0 and L is the prime subfield for every
    # small column. Partners on a line differ by 1 in a.
    for u0, a, c, z in product(V, U, V, range(2)):
        u = u0 ^ a
        for j in range(K):
            v = c ^ U[2*z+j]
            assert (u,v) not in seen
            seen.add((u,v))
            for counter, x in zip(hit,big):
                counter[v ^ mul(8,x,u)] += 1
            for w in small:
                c0 = c ^ mul(8,w,a)
                assert c0 in V
                c2 = c0 ^ mul(8,w,a ^ 1)
                for h in range(K):
                    u2, v2 = u ^ 1, c2 ^ U[2*z+h]
                    slope = mul(8, v2 ^ v, inv[u ^ u2])
                    assert pi(slope) == pi(w) and slope not in big
    assert len(seen) == q*q
    assert all(len(c) == q and set(c.values()) == {q} for c in hit)
    print(f"All {q*q} targets passed in the explicit two-schedule plane.")


def interpolation():
    """Vary the reference dimension independently of nK, without logs."""
    from fractions import Fraction
    for b in range(2, 10):
        for rank, k, u in product((1, 2, 3, 7, 16, 31, 257, 1001), range(9), range(9)):
            if u > k:
                continue
            x = Fraction(2 ** (b*(k-u)), rank)
            for s in range(b//2+1):
                assert min(1, x)**b <= x**(2*s)
    for ell in [*range(8, 121), 160, 320, 640, 1280, 2560]:
        b = 1 << ell
        for f in {1, ell, 1 << (ell//40)}:
            K = 1 << ((f*f*ell - 1).bit_length())
            d = f*ell
            t = 1 << (((8*b*f-1).bit_length()+7)//8)
            q = t**8
            assert 8*b*f <= q < 2048*b*f
            r = (q*q*f-1).bit_length()
            assert 2**(r-1) < q*q*f <= 2**r
            assert d*f <= K < 2*d*f
            if f**40 <= b and ell >= 1280:
                assert t > K*K and t > f*f*ell*ell
            if t > K*K:
                assert t*t//K >= t and t*t > K*d and q//2 >= 2*b+1
                assert (t**6//2)*(t+1)*(t*t//K) > 2*b*K+1
    print("Reference-rank interpolation and finite tower parameters passed.")


if __name__ == "__main__":
    geometry(2, 2, 1)
    geometry(4, 4, 3)
    complete_plane()
    interpolation()
