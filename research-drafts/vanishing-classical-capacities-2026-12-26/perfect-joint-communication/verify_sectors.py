"""Binary linear tests for the joint Bell-sector theorem, Section 4."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations

from verify_sharp import rank, kernel, acting, dot, alternating


if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def span(vs):
    S = [0]
    for v in vs:
        S.extend([x ^ v for x in S])
    return S


def polar(A, x, y):
    return dot(x, acting(A, y))


def forms():
    for s in (4, 6):
        vs = [v for v in range(1 << (s-1), 1 << s) if dot(v, v) == 0]
        assert len(vs) == 1 << (s-2)
        total = 0
        law, singles, doubles = Counter(), Counter(), Counter()
        for A in alternating(s):
            if rank(A) != s:
                continue
            total += 1
            yes = [v for v in vs if acting(A, v) == v]
            law[len(yes)] += 1
            singles.update(yes)
            doubles.update(combinations(yes, 2))
        for v in vs:
            assert singles[v]*((1 << (s-1))-1) == total
        for v, w in combinations(vs, 2):
            denom = (1 << (s-2)) - 2*(1-dot(v, w))
            assert doubles[v, w]*denom == singles[v]
        assert 16*(total-law[0]) >= total
        print(f"{s} coordinates, {total} nonsingular forms, count law {sorted(law.items())}.")


def triangle():
    # Three targets of width two, with a different coordinate on each
    # of the two incident edges at any vertex. The suffix is the last bit.
    A = [1 << (i ^ 1) for i in range(12)]
    for i in range(3):
        j, k = 4*i+2, 4*((i+1) % 3)+3
        A[j] |= 1 << k
        A[k] |= 1 << j
    assert set(span(kernel(A, 12))) == {0, 0x444, 0x888, 0xccc}
    return A


def plane():
    # All four affine lines over F2, with both measured columns.
    lines = list(product(range(2), repeat=2))
    points = [(x, (a*x) ^ c) for a, c in lines for x in (0, 1)]
    incidence = [sum(int(p == u) << j for j, p in enumerate(points)) for u in lines]
    A = []
    for i in range(8):
        row = (1 << (i ^ 1)) | (1 << i)
        for v in incidence:
            if (v >> i) & 1:
                row ^= v
        A.append(row)
    for i, j in product(range(8), repeat=2):
        assert ((A[i] >> j) & 1) == int(i != j and
                                        (i//2 == j//2 or points[i] == points[j]))
    Z = 0xff
    assert acting(incidence, Z) == acting(A, Z) == 0
    assert all((Z >> (2*i+1)) & 1 for i in range(4))
    return A


def sectors(A, s):
    """Exhaust the joint Pauli test set in every flagged branch for m=1."""
    n = len(A)
    M = n//s
    kernel_basis = kernel(A, n)
    R = span(kernel_basis)
    coeff = {z: k for k, z in enumerate(R)}
    assert len(R) == len(coeff) == 1 << (n-rank(A))
    first = [range(1 << s) for _ in range(M)]
    law = Counter()
    for h in product(range(1 << (s-1)), repeat=M):
        # Reindex the uniform flag by the prefix of its nonzero surviving vector.
        basis = [(g | (1 << (s-1))) << (s*i) for i, g in enumerate(h)]
        H = span(basis)
        for i in range(M):
            G = [x << (s*i) for x in first[i]]
            checks = [(x, y) for x, y in product(G, H) if acting(A, x ^ y) == 0]
            available = set(x ^ y for x, y in product(G, H))
            t = rank([z for z in R if z in available])
            assert len(checks) == 2**(1+t)
            assert sum(x == y for x, y in checks) == 2
            for (x, y), (u, v) in combinations(checks, 2):
                assert polar(A, x, u) == polar(A, y, v)
            # Independent word and radical signs, represented by a binary
            # linear map up to fixed signs from the choice of Pauli phases.
            observations = [((x >> (s*i+s-1)) & 1) | (coeff[x ^ y] << 1) for x, y in checks]
            assert rank(observations) == t+1
            fibres = Counter(acting(observations, m) for m in range(2*len(R)))
            assert len(fibres) == len(checks) and len(set(fibres.values())) == 1
            law[t] += 1
    mean = F(sum(t*v for t, v in law.items()), sum(law.values()))
    print(f"{sum(law.values())} flags, extra sign law {sorted(law.items())}, mean {mean}.")
    assert law[0] > 0 and mean > 0
    return mean


if __name__ == "__main__":
    forms()
    sectors(plane(), 2)
    assert sectors(triangle(), 4) == F(1, 32)
