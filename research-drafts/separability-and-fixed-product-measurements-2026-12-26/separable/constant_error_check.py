"""Finite rational checks for constant-error.tex. Run with leancap-run python3 -B."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def affine():
    """Full covariance operator for three output bits on four input bits."""
    q = 16
    counts = Counter()
    grams = Counter()
    total = 0
    for a, b, c in product(range(1, q), repeat=3):
        if b == a or c in (a, b, a ^ b):
            continue
        fibers = [[] for _ in range(8)]
        for x in range(q):
            y = sum(((x & f).bit_count() % 2) << j for j, f in enumerate((a, b, c)))
            fibers[y].append(x)
        # Translating a fixed target label by all eight vectors visits each fiber.
        for fiber in fibers:
            assert len(fiber) == 2
            counts.update(fiber)
            grams.update(product(fiber, repeat=2))
            total += 1
    assert total == 15*14*12*8
    for x, y in product(range(q), repeat=2):
        assert F(counts[x], 2*total) == F(1, q)
        covariance = F(grams[x, y], 4*total)-F(1, q*q)
        assert covariance == F(7, q-1)*(F(int(x == y), q)-F(1, q*q))
    print("Affine selectors and all covariance entries:", total, q*q)


def parity():
    """Small illustrative inconsistency system, incidence labels on K5.

    A four-valent vertex takes three free bits. Its last bit, on the outgoing
    cycle edge, gives the required vertex parity. One vertex has odd parity.
    This finite system checks the moment identities, not asymptotic expansion.
    """
    vertices = range(5)
    edges = list(combinations(vertices, 2))
    incident = {}
    signs = (1, 0, 0, 0, 0)
    for i in vertices:
        last = (i+1) % 5
        for a, j in enumerate(sorted(set(vertices)-{i, last})):
            incident[i, j] = (1 << (3*i+a), 1)
        incident[i, last] = (7 << (3*i), (-1)**signs[i])

    # Give each edge one formal variable. Substitute it for free incidences.
    edge_mask = {}
    for i in vertices:
        for j in vertices:
            if j != i and j != (i+1) % 5:
                bit, _ = incident[i, j]
                edge_mask[bit] = 1 << edges.index(tuple(sorted((i, j))))

    signed = {}
    for n in range(3):
        for subset in combinations(vertices, n):
            cut = sum(1 << j for j, (a, b) in enumerate(edges)
                      if (a in subset) != (b in subset))
            assert cut not in signed
            signed[cut] = (-1)**sum(signs[i] for i in subset)

    def moment(mask):
        m = 0
        while mask:
            bit = mask & -mask
            m ^= edge_mask[bit]
            mask ^= bit
        return signed.get(m, 0)

    # Verify positivity on all squares through block degree one.
    masks = [0] + [z << (3*i) for i in vertices for z in range(1, 8)]
    rows = [[moment(a ^ b) for b in masks] for a in masks]
    for a, row in enumerate(rows):
        assert row[a] == 1
        for b, value in enumerate(row):
            if value:
                assert row == [value*x for x in rows[b]]

    agree = []
    for i, j in edges:
        a, s = incident[i, j]
        b, r = incident[j, i]
        agree.append((a ^ b, s*r))
        # Invert the two-label Fourier transform and check the full marginal.
        weights = []
        for u, v in product(range(8), repeat=2):
            x = (u << (3*i)) | (v << (3*j))
            weight = sum(moment(mask)*(-1)**((mask & x).bit_count())
                         for h, k in product(range(8), repeat=2)
                         for mask in [(h << (3*i)) | (k << (3*j))])
            legal = s*r*(-1)**(((a ^ b) & x).bit_count()) == 1
            assert weight == 2*legal
            weights.append(weight)
        assert sum(weights) == 64
    violations = Counter(sum(s*(-1)**((mask & x).bit_count()) < 0
                             for mask, s in agree) for x in range(8**5))
    assert min(violations) == 1 and all(n % 2 for n in violations)

    # At k=1, collision probability 1/5 and two orientations per edge.
    # Acceptance probability (no bad pair) is a Fourier polynomial.
    p = [(0, F(10, 25))] + [(mask, F(s, 25)) for mask, s in agree]
    mean = sum(c*moment(a) for a, c in p)
    second = sum(c*d*moment(a ^ b) for a, c in p for b, d in p)
    assert mean == F(4, 5) and second == mean**2
    assert mean > 1-F(1, 5)-F(2*min(violations), 25)
    print("Degree-one Gram order, actual assignments and first moments:",
          len(masks), sum(violations.values()), mean, second)


def collisions():
    # Enumerate laws on five atoms and both two- and four-register events.
    # In this example neighboring vertices have incompatible labels.
    checks = 0
    for w in product(range(4), repeat=5):
        n = sum(w)
        if not n:
            continue
        bad = {(i, j) for i, j in product(range(5), repeat=2) if abs(i-j) <= 1}
        p = F(sum(w[i]*w[j] for i, j in bad), n*n)
        cross = F(sum(w[i]*w[j]*w[k] for i, j, k in product(range(5), repeat=3)
                      if (i, j) in bad and (i, k) in bad), n**3)
        assert cross*cross <= 3**4 * p**3

        for size in (2, 4):
            cnt = comb(size, 2)
            total = first = second = 0
            for seq in product(range(5), repeat=size):
                mass = 1
                for i in seq:
                    mass *= w[i]
                z = sum(pair in bad for pair in combinations(seq, 2))
                total += (z > 0)*mass
                first += z*mass
                second += z*z*mass
            assert F(first, n**size) == cnt*p
            assert F(second, n**size) == (cnt*p + 6*comb(size, 3)*cross
                                           + 6*comb(size, 4)*p*p)
            assert total*second >= first*first
            checks += 1
    print("Pair overlap, second moment and hit inequalities:", checks)


def product_test():
    # All symmetric two-qubit amplitudes in a small box.
    states = [(a, b, b, c) for a, b, c in product(range(-2, 3), repeat=3)
              if a or b or c]
    tested = 0

    def swap(u, v, mask):
        return sum(u[i]*v[j]*u[i ^ ((i ^ j) & mask)]*v[j ^ ((i ^ j) & mask)]
                   for i, j in product(range(4), repeat=2))

    selftest = {u: sum(swap(u, u, c) for c in range(4)) for u in states}
    for u, v in product(states, repeat=2):
        t = [swap(u, v, c) for c in range(4)]
        assert sum(t)**2 <= selftest[u]*selftest[v]
        assert sum(t) <= 2*(t[0]+t[3])
        a, b, _, c = u
        d, e, _, f = v
        # Swap on one position equals the overlap of the two reduced matrices.
        assert t[1] == t[2] == ((a*a+b*b)*(d*d+e*e) +
                                 (b*b+c*c)*(e*e+f*f) + 2*b*e*(a+c)*(d+f))
        tested += 1
    print("Product tests on pairs of symmetric inputs:", tested)


if __name__ == "__main__":
    affine()
    parity()
    collisions()
    product_test()
