"""Exact checks of the two Fourier bounds and the single-plane coupling."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import factorial
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


@lru_cache(None)
def mul(l, x, y):
    poly = {2: 7, 3: 11, 4: 19, 5: 37, 6: 67, 7: 131, 8: 285}[l]
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x >> l:
            x ^= poly
        y >>= 1
    return z


def walsh(a):
    """Unnormalized binary Fourier transform in character order."""
    v = list(a)
    n = len(v)
    assert n and not n & (n - 1)
    i = 1
    while i < n:
        for k in range(0, n, 2*i):
            for j in range(k, k+i):
                v[j], v[j+i] = v[j] + v[j+i], v[j] - v[j+i]
        i *= 2
    return v


def graph(l, m, tables, A, cover):
    q, r = 2**l, 2**m
    n = q*r
    sums, counts = [0]*n, [0]*n
    for f in tables:
        assert len(f) == q and all(0 <= x < r for x in f)
        error = [i + q*f[i] for i in range(q)]
        mask = [int(v % q + q*f[v % q] == v) for v in range(n)]
        for i, u in enumerate(walsh(mask)):
            sums[i] += u*u
        for u, v in product(error, repeat=2):
            counts[u ^ v] += 1
    den = len(tables)*q*q
    assert counts[0]*q == den and sums[0] == den and sum(sums) == den*r
    assert sum(counts) == den and walsh(counts) == sums
    assert max(sums[1:])*q <= A*den
    assert max(counts[1:])*n <= A*den
    missing = [y for y in range(n) if y % q and not counts[y]]
    if cover:
        assert not missing
    # h is scaled by den. The Fourier transform below is scaled by n*den.
    h = [0] + [q*x for x in sums[1:]]
    assert walsh(h) == [n*q*c - q*den for c in counts]
    mean = F(r-1, r)*den
    e = [a-mean for a in h]
    eh = walsh(e)
    assert eh[0] == 0 and max(map(abs, eh))*r <= n*A*den
    assert max(map(abs, e)) <= A*den
    return [F(x, den) for x in sums], len(missing)


def laws():
    cubic, linear, gaps, modifications = 0, 0, 0, 0
    sample = []
    for l in range(2, 9):
        q = 2**l
        for a in range(1, q):
            assert {mul(l, a, x) for x in range(q)} == set(range(q))
        for m in range(l, 0, -2):
            mask = 2**m - 1
            f = [mul(l, x, mul(l, x, x)) & mask for x in range(q)]
            u, missing = graph(l, m, [f], 4, False)
            cubic += 1
            gaps += bool(missing)
            for a in range(1, q):
                assert max(Counter(f[x] ^ f[x ^ a] for x in range(q)).values()) <= 2*q//(mask+1)
            if l <= 5:
                flags = [[mul(l, a, x) & mask for x in range(q)] for a in range(q)]
                w, _ = graph(l, m, flags, 1, True)
                assert w[1:q] == [0]*(q-1) and set(w[q:]) == {F(1, q)}
                linear += 1
                if (l, m) == (3, 1):
                    sample = [w, u]
            if (l, m) in [(5, 1), (6, 2), (7, 3), (8, 4)]:
                # A fixed one-entry change. Test all prefix differences and
                # all frequencies, including the exceptional derivatives.
                if not missing:
                    continue
                changed = None
                for y in range(1, mask+1):
                    g = f.copy()
                    g[0] ^= y
                    if all(len({g[z] ^ g[z ^ a] for z in range(q)}) == mask+1
                           for a in range(1, q)):
                        changed = g
                        break
                if changed:
                    graph(l, m, [changed], 16, True)
                    modifications += 1
    assert modifications and gaps
    print(f"{cubic} cubics, {linear} linear mixtures, {gaps} incomplete cubic difference sets, "
          f"{modifications} complete one-entry modification(s).")
    return sample


def coefficients(rng, n, labels):
    # A positive operator on five qubits and a two-dimensional memory.
    # Use the phase-free X^a Z^b representatives. The Hermitian phase
    # cancels from every squared Hilbert-Schmidt norm.
    amp = [[[(rng.randrange(-4, 5)) for _ in range(2**n)] for _ in range(2)]
           for _ in range(3)]
    a = []
    for label in labels:
        x, z = label % 2**n, label >> n
        signs = [1 - 2*((z & j).bit_count() % 2) for j in range(2**n)]
        Fv = [[sum(signs[j]*psi[r][j]*psi[s][j ^ x]
                   for j in range(2**n) for psi in amp) for s in range(2)]
              for r in range(2)]
        assert Fv[1][0] == (-1)**((x & z).bit_count())*Fv[0][1]
        # Sandwich by a non-scalar diagonal positive matrix on memory.
        a.append(sum(((r+1)*(s+1)*Fv[r][s])**2 for r, s in product(range(2), repeat=2)))
    assert min(a) >= 0 and min(walsh(a)) >= 0
    return a


def dual(sample):
    rng, q, n, A = Random(761), 8, 16, 4
    checked = 0
    for basis in [[0, 5, 1, 6, 2, 7, 3, 8], [0, 1, 2, 3, 4, 5, 6, 7]]:
        # In the second case the restricted symplectic form is degenerate.
        labels = [sum((1 << v) for j, v in enumerate(basis) if i >> j & 1)
                  for i in range(n*n)]
        for _ in range(5):
            a = coefficients(rng, 5, labels)
            for laws in product(sample, repeat=2):
                h = [[F(0)] + [q*x for x in law[1:]] for law in laws]
                exact = sum(a[i+n*j]*laws[0][i]*laws[1][j]
                            for i, j in product(range(1, n), repeat=2))
                expanded = F(0)
                for mask in range(4):
                    w = [[x-F(1, 2) if mask >> d & 1 else F(1, 2) for x in row]
                         for d, row in enumerate(h)]
                    f = [w[0][k % n]*w[1][k // n] for k in range(n*n)]
                    term = sum(x*y for x, y in zip(a, f))
                    assert term*n*n == sum(x*y for x, y in zip(walsh(a), walsh(f)))
                    centered = mask.bit_count()
                    assert abs(term) <= A**centered*sum(a)
                    assert abs(term) <= n*n*F(A, 2)**centered*a[0]
                    expanded += term
                assert exact*q*q == expanded
                # lambda = 1/2, k = 2, m = 1. Check
                # expanded^2 <= (1 + A/sqrt(2))^4 * sum(a) * n^2 a(0)
                # in Q(sqrt(2)), without using floating point.
                r, s = F(1), F(0)
                for _ in range(4):
                    r, s = r+A*s, s+F(A, 2)*r
                D = sum(a)*n*n*a[0]
                diff = expanded**2-r*D
                assert diff <= 0 or diff**2 <= 2*(s*D)**2
                checked += 1
    print(f"{checked} matrix-valued two-block Fourier comparisons passed.")


def orbit_checks():
    # Illustrate the simultaneous shear move over F_8. Coordinates are
    # relative to (x,y)=(0,0), and z=0 is a measured column.
    q = 8
    fields = range(q)
    columns = (0, 1, 2)
    lines = list(product(fields, repeat=2))
    group = list(product(range(1, q), fields))

    def act(g, l):
        u, t = g
        a, d = l
        return mul(3, u, a) ^ t, mul(3, u, d)

    def forbidden(A, B, u):
        assert all((not d and not e) or mul(3, u, d) != e
                   for (_, d), (_, e) in product(A, B))
        sets = {}
        for t in fields:
            moved = [act((u, t), l) for l in A]
            if set(moved) & set(B):
                continue
            sets[t] = {z for z in range(1, q) if any(
                mul(3, a ^ c, z) == d ^ e for (a, d), (c, e) in product(moved, B))}
        bound = len(A)*len(B)
        assert len(sets) >= q-bound and max(map(len, sets.values())) <= bound
        assert max(Counter(z for s in sets.values() for z in s).values(), default=0) <= bound
        return sets

    def compatible(S):
        return all(len({mul(3, z, a) ^ d for a, d in S}) == len(S) for z in columns)

    def norm(S):
        return tuple(sorted(S))

    def moved(g, S):
        return norm(act(g, l) for l in S)

    def orbit(S):
        return Counter(moved(g, S) for g in group)

    # Check invariance under orbit averaging of each legal 1- and 2-set,
    # with a mark at the origin and with the point missed.
    checked = 0
    for j, marked in product((1, 2), (False, True)):
        law = [S for S in combinations(lines, j)
               if compatible(S) and any(not d for a, d in S) == marked]
        assert law
        avg = Counter()
        for A in law:
            B = ((3, 0), (5, 7)) if marked else ((1, 2),)
            u = next(v for v in range(1, q)
                     if all((not d and not e) or mul(3, v, d) != e
                            for (_, d), (_, e) in product(A, B)))
            bad = forbidden(A, B, u)
            feasible = [t for t, S in bad.items() if S.isdisjoint(columns)]
            if not feasible:
                continue
            # Deliberately biased choices. The common last action has
            # uniform marginals over each orbit, even after these moves.
            C = moved((u, min(feasible)), A)
            assert compatible(C) and orbit(C) == orbit(A)
            assert not set(C).intersection(B)
            assert all(not (mul(3, z, a ^ c) == d ^ e) or (marked and z == d == e == 0)
                       for (a, d), (c, e), z in product(C, B, columns))
            avg.update(orbit(C))
            checked += 1
        assert sum(avg.values()) == len(group)*len(law)
        assert set(avg) == set(law) and set(avg.values()) == {len(group)}
        if not marked:
            full = [S for S in combinations(lines, j) if compatible(S)]
            total = Counter(norm((a, d ^ y) for a, d in S) for S in law for y in fields)
            assert set(total) == set(full) and set(total.values()) == {q-j}
    print(f"{checked} adaptive shear moves with exact orbit marginals passed.")


def grids():
    # One representative interior point of every interval cut out by the
    # breakpoints of all p shifted quantiles. Integrate each marginal.
    cases = 0
    for L in range(2, 11):
        W = sum(F(1, factorial(j)) for j in range(L))
        law = [(1-F(1, factorial(L)))/W] + [1/(factorial(j)*W) for j in range(1, L+1)]
        assert sum(law) == sum(j*w for j, w in enumerate(law)) == 1
        for probs in [law, [j*w for j, w in enumerate(law)]]:
            cdf = [sum(probs[:i+1]) for i in range(L+1)]
            second = sum(j*j*w for j, w in enumerate(probs))
            assert second <= 5
            p = 2*L*L+1
            # Use a uniform shift on one mesh cell and random cyclic rotations.
            cuts = sorted({F(0), F(1)} | {(p*x) % 1 for x in cdf})
            avg = Counter()
            for a, b in zip(cuts, cuts[1:]):
                sample = [next(j for j, x in enumerate(cdf) if (a+b+2*i) < 2*p*x)
                          for i in range(p)]
                B = sum(j*j for j in sample)
                assert B <= p*second + L*L
                size = 0
                for j in sorted(sample, reverse=True):
                    assert j*size <= B
                    size += j
                    avg[j] += (b-a)/p
                cases += 1
            assert [avg[j] for j in range(L+1)] == probs
    print(f"{cases} quantile cells integrated exactly, including the marked laws.")


if __name__ == "__main__":
    dual(laws())
    orbit_checks()
    grids()
