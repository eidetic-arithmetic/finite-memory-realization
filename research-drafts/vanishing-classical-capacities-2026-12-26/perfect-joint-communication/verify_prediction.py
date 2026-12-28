"""Exact small tests of the predictor, spin and resolvent identities in §5."""

from fractions import Fraction as Q
from itertools import permutations, product

from verify_collision import diag, mix, mul, tr, transpose

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def inv(a):
    n = len(a)
    aug = [[Q(x) for x in row + col] for row, col in zip(a, diag([1]*n))]
    for i in range(n):
        k = next(k for k in range(i, n) if aug[k][i])
        aug[k], aug[i] = aug[i], aug[k]
        aug[i] = [y / aug[i][i] for y in aug[i]]
        for j in range(n):
            if j != i:
                aug[j] = [x - aug[j][i]*y for x, y in zip(aug[j], aug[i])]
    b = [row[n:] for row in aug]
    assert mul(a, b) == diag([1]*n)
    return b


def reflections():
    rotations = [
        (1, 0, 0), (1, 1, 0), (0, 1, 1),
        (1, -2, 3), (1, 1, 1), (5, 12, 0),
    ]
    for v in rotations:
        n = sum(x*x for x in v)
        z = [[int(i == j) - Q(2*v[i]*v[j], n)
              for j in range(3)] for i in range(3)]
        assert mul(z, z) == diag([1]*3)
        yield z


def complementary():
    ids = diag([1]*3)
    unit = Q(1, 2)
    tight = strict = 0
    for root in ((1, 0, 0), (3, 4, 0), (1, 2, 2), (2, 3, 6)):
        for r, z in product(set(permutations(root)), reflections()):
            norm_sq = sum(x*x for x in r)
            p = [Q(x*x, norm_sq) for x in r]
            u = diag(p)
            v = mul(z, u, z)
            a = mix([(unit, u), (unit, v)])
            d = [[Q(x, norm_sq) for x in row] for row in mul(diag(r), z, diag(r))]
            h = [[2*d[i][j]/(p[i]+p[j]) if p[i]+p[j] else 0
                  for j in range(3)] for i in range(3)]
            assert mix([(unit, mul(h, u)), (unit, mul(u, h))]) == d
            beta = tr(mul(d, h))
            assert beta == tr(mul(u, h, h)) and 0 <= beta <= 1
            supported = [(p[i], p[j], z[i][j]**2)
                         for i, j in product(range(3), repeat=2) if p[i]+p[j]]
            assert sum(w*(x+y)/2 for x, y, w in supported) == 1
            assert sum(w*2*x*y/(x+y) for x, y, w in supported) == beta
            for t in (Q(1, 61), Q(2, 3), Q(1), Q(83)):
                shifted = [[x + t*y for x, y in zip(row, col)]
                           for row, col in zip(a, ids)]
                optimum = tr(inv(shifted))
                relaxed = sum(z[i][j]**2/(t+(p[i]+p[j])/2)
                              for i, j in product(range(3), repeat=2))
                assert optimum <= relaxed
                if mul(u, v) == mul(v, u):
                    assert optimum == relaxed
                    tight += 1
                else:
                    assert optimum < relaxed
                    strict += 1
    assert tight and strict
    print(f"Predictor and resolvent checks passed for {tight} equal and {strict} strict cases.")

def spin():
    # Real Pauli representatives. A missing phase i is immaterial both
    # to the squared coefficients and to the conjugations.
    from itertools import combinations

    g = [[1, 2, 5], [-2, 4, -1], [6, -2, 1], [3, 7, -4]]
    f = mul(g, transpose(g))
    mass = tr(mul(f, f))
    paulis = [[[(-1)**((z & j).bit_count()) if i == j ^ x else 0
                for j in range(4)] for i in range(4)]
              for z, x in product(range(4), repeat=2)]
    coeff = [Q(tr(mul(f, a))**2, 4*mass) for a in paulis]
    assert sum(coeff) == 1
    affinity = [Q(tr(mul(f, a, f, transpose(a))), mass) for a in paulis]
    masks = [sum(1 << j for j, w in enumerate(paulis) if mul(a, w) != mul(w, a))
             for a in paulis]
    for i, mask in enumerate(masks):
        assert sum(c for j, c in enumerate(coeff) if mask >> j & 1)*2 == 1-affinity[i]
    bases = 0
    for basis in combinations(range(1, 16), 4):
        labels = [sum(((masks[i] >> j) & 1) << k for k, i in enumerate(basis))
                  for j in range(16)]
        if len(set(labels)) < 16:
            continue
        bases += 1
        assert 2*sum(l.bit_count()*w for l, w in zip(labels, coeff)) == sum(
            1-affinity[i] for i in basis)
        parts = [(0xffff, 0)]
        for i in basis:
            parts = [(a & bits, d+k) for a, d in parts
                     for k, bits in enumerate((~masks[i], masks[i]))]
        assert all(a.bit_count() == 1 and labels[a.bit_length()-1].bit_count() == d
                   for a, d in parts)
    assert bases == 840
    print(f"Spin derivative and splitting identities passed on all {bases} unordered bases.")


def witness(root):
    # Integer amplitudes for the vacuum and the single excitations.
    # A_i is the real Jordan-Wigner string Z_0 ... Z_(i-1) X_i.
    from collections import defaultdict

    p, dim = root**2, 1 << root**2
    sign = lambda i, x: (-1)**((x & ((1 << i)-1)).bit_count())
    for i in range(p):
        for j in range(i):
            for x in range(dim):
                assert sign(i, x) * sign(j, x ^ (1 << i)) == (
                    -sign(j, x)*sign(i, x ^ (1 << j)))
    norm_sq = 2*p*dim
    for i, outcome in product(range(p), (-1, 1)):
        vectors = defaultdict(lambda: [0, 0])
        for x in range(dim):
            for j in range(-1, p):
                mark = 0 if j == -1 else 1 << j
                val = root if j == -1 else sign(j, x)
                y = x ^ mark
                # Apply twice the sign projector, then group by the
                # measured register, unused reference and other memories.
                rest = mark & ~(1 << i)
                vectors[y, x, rest][int(j == i)] += val
                vectors[y ^ (1 << i), x, rest][int(j == i)] += outcome*val*sign(i, y)
        gram = mul(transpose(list(vectors.values())), list(vectors.values()))
        assert tr(gram) == 2*norm_sq
        conditioned = [[Q(v, 2*norm_sq) for v in row] for row in gram]
        a, c = Q(1, 2*p), Q(outcome, 2*root)
        assert conditioned == [[1-a, c], [c, a]]
        assert (1-2*a)**2+4*c*c == 1-Q(1, p)+Q(1, p*p)
    print(f"All sign-conditioned reductions for {p} disjoint qubit memories passed.")


if __name__ == "__main__":
    complementary()
    spin()
    witness(2)
    witness(3)
