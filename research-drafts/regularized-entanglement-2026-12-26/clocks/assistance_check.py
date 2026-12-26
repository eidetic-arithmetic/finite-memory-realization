"""Exact checks of the matrix identities in assistance.tex."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random


def coords(d, n):
    return list(product(range(d), repeat=n))


def inner(A, B):
    return sum(value * B.get(pair, 0) for pair, value in A.items())


def channel(d, swap):
    """Integer Choi blocks of the channel times d-1."""
    symbols = range(d)
    block = defaultdict(Counter)
    w = {}
    for x, y in product(symbols, repeat=2):
        u, v = (y, x) if swap else ((2*x+y) % d, (-3*x-2*y) % d)
        w[x, y] = u, v
        block[x, x][y, y] += 1
        block[u, x][v, y] -= 1
    assert all(w[image] == index for index, image in w.items())
    assert {(x, y) for x, y in w if w[x, y] == (x, y)} == {
        (x, x if swap else -x % d) for x in symbols}
    if not swap:
        matrix = [(x, y, u, v) for (x, y), (u, v) in w.items()]
        for i, j in combinations(range(4), 2):
            assert len({(row[i], row[j]) for row in matrix}) == d**2
        transpose = {(x, v): (u, y) for (x, y), (u, v) in w.items()}
        assert all(transpose[pair] == key for key, pair in transpose.items())
    for i, j in product(symbols, repeat=2):
        assert sum(block[i, j][b, b] for b in symbols) == (i == j)*(d-1)
        assert sum(block[b, b][i, j] for b in symbols) == (i == j)*(d-1)
        for k, l in product(symbols, repeat=2):
            assert inner(block[i, j], block[k, l]) == (
                int((i, j) == (k, l)) + (d-2)*(i == j)*(k == l))
    return block


def bell_projector(d):
    """Bell tests on small diagonal projectors and selected entangled states."""
    A = coords(d, 2)
    rng = Random(272)
    for size in (1, 3, 8, 20, d*d):
        S = rng.sample(A, size)
        X = {(a, a): 1 for a in S}
        for site in (0, 1):
            probabilities = Counter()
            for a in S:
                probabilities[a[site]] += 1
            other = 1-site
            reduced = Counter()
            for (a, b), value in X.items():
                if a[other] == b[other]:
                    reduced[a[site], b[site]] += value
            projection = Counter()
            for (a, b), value in X.items():
                if a[other] == b[other]:
                    for i in range(d):
                        left = tuple(i if j == other else a[j] for j in (0, 1))
                        right = tuple(i if j == other else b[j] for j in (0, 1))
                        projection[left, right] += value
            assert inner(X, projection) == inner(reduced, reduced)
            assert inner(X, projection) == sum(v*v for v in probabilities.values())
            q = Fraction(inner(X, projection), d*size)
            assert 0 <= q <= 1


def partial_trace(X, keep):
    out = Counter()
    for (a, b), value in X.items():
        if all(x == y for i, (x, y) in enumerate(zip(a, b)) if i not in keep):
            out[tuple(a[i] for i in keep), tuple(b[i] for i in keep)] += value
    return out


def weighted_purity(d, swap):
    block = channel(d, swap)
    rng = Random(142)
    coeff = {(a, i): rng.choice((-2, -1, 1, 2))
             for a in coords(d, 2) for i in range(4)
             if rng.randrange(5) == 0}
    X, W = Counter(), Counter()
    # Joint vector with amplitudes H[a,i] has input marginal X = H H*.
    for (a, i), (b, j) in product(coeff, repeat=2):
        z = coeff[a, i]*coeff[b, j]
        if i == j:
            X[a, b] += z
        first = block[a[0], b[0]]
        second = block[a[1], b[1]]
        for (c, e), (f, g) in product(first, second):
            W[(c, f, i), (e, g, j)] += z*first[c, e]*second[f, g]
    lam = Fraction(1, (d-1)**2)
    purity = 0
    for kept in ((), (0,), (1,), (0, 1)):
        h = len(kept)
        red = partial_trace(X, kept)
        purity += (d*lam)**(2-h)*(1-lam)**h*inner(red, red)
    assert purity == Fraction(d**2 * inner(W, W), (d-1)**4)
    print("Dimension", d, "swap", swap, "normalized weighted purity",
          purity/inner(X, X))


if __name__ == "__main__":
    bell_projector(7)
    weighted_purity(7, False)
    for size in (2, 3, 7):
        weighted_purity(size, True)


def recovery_check():
    # Gaussian integers stored as complex numbers, all intermediate
    # integers far below 2**53. Ignore common normalization constants.
    # R has two entries. Its marginal is proportional to diag(1,4).
    A, R = coords(2, 2), range(2)
    rng = Random(8001)
    panels = []
    for _ in range(5):
        vec = {}
        for a in A:
            r = a[0] ^ a[1]
            vec[a, r] = (1+r)*rng.choice([1, -1, 1j, -1j])
        panels.append(vec)
    omega = {}
    for a, r, b, s in product(A, R, A, R):
        omega[a, r, b, s] = sum(v.get((a, r), 0)*v.get((b, s), 0).conjugate()
                                for v in panels)
    for r, s in product(R, repeat=2):
        assert sum(omega[a, r, a, s] for a in A) == 10*(1+r)**2*(r == s)
    D = [2, 1]  # proportional to inverse square root of R-marginal
    eta = {}
    for a, b, c, e in product(A, repeat=4):
        eta[a, b, c, e] = sum(omega[e, s, b, r]*omega[a, r, c, s]*D[r]*D[s]
                              for r, s in product(R, repeat=2))
    for S in ((), (0,), (1,), (0, 1)):
        other = tuple(j for j in range(2) if j not in S)
        red = Counter()
        for (a, r, c, s), value in omega.items():
            if all(a[j] == c[j] for j in other):
                red[tuple(a[j] for j in S), r, tuple(c[j] for j in S), s] += value
        purity = sum(v*v.conjugate()*D[r]*D[s]
                     for (_, r, _, s), v in red.items())
        contraction = sum(v for (a, b, c, e), v in eta.items()
                          if all(a[j] == b[j] and c[j] == e[j] for j in S)
                          and all(a[j] == c[j] and b[j] == e[j] for j in other))
        assert purity == contraction
    print("One recovery, all four purities verified.")


if __name__ == "__main__":
    recovery_check()
