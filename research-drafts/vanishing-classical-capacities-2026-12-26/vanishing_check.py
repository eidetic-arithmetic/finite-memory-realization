"""Exact small examples for vanishing.tex. Run with Python 3."""

from fractions import Fraction
from itertools import combinations, product


def dot(x, y):
    return (x & y).bit_count() & 1


def field_product(x, y, modulus):
    value = 0
    order = 1 << (modulus.bit_length() - 1)
    while y:
        if y & 1:
            value ^= x
        x <<= 1
        if x >= order:
            x ^= modulus
        y >>= 1
    return value


def evaluate(polynomial, x, modulus):
    y = 0
    for coefficient in reversed(polynomial):
        y = field_product(y, x, modulus) ^ coefficient
    return y


def extraction():
    # One-bit extraction on four-bit words, using an eight-bit seed.
    modulus = 0b10011
    for word in range(1, 16):
        poly = tuple((word >> i) & 1 for i in range(4))
        signs = [
            (-1) ** (field_product(r, evaluate(poly, h, modulus), modulus) & 1)
            for h, r in product(range(16), repeat=2)
        ]
        assert 0 <= sum(signs) <= 3 * 16
    # A smaller graph design, over F_8, with quintuple coefficients.
    # It suffices to compare every nonzero difference with zero.
    for poly in product(range(8), repeat=5):
        if any(poly):
            assert sum(evaluate(poly, x, 0b1011) == 0 for x in range(8)) <= 4


def matvec(rows, x):
    return sum(dot(v, x) << i for i, v in enumerate(rows))


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def alternating_forms(n):
    for mask in product((0, 1), repeat=n * (n-1) // 2):
        rows = [0] * n
        for (i, j), active in zip(combinations(range(n), 2), mask):
            if active:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        if rank(rows) == n:
            yield tuple(rows)


def control_pair(x, y):
    x0, x1 = x & 15, x >> 4
    y0, y1 = y & 15, y >> 4
    return (field_product(x0, y1, 0b10011) ^
            field_product(x1, y0, 0b10011)) & 1


def control_graph(slope, x):
    return x | (field_product(slope, x, 0b10011) << 4)


def control_bases():
    bases = []
    for slope in range(16):
        labels = {control_graph(slope, x) for x in range(16)}
        assert len(labels) == 16
        assert all(not control_pair(x, y) for x, y in product(labels, repeat=2))
        assert all(labels.intersection(other) == {0} for other in bases)
        bases.append(labels)
    # Each form has uniform J v on nonzero functionals killing v.
    forms = list(alternating_forms(4))
    for v in range(1, 16):
        images = [matvec(form, v) for form in forms]
        allowed = {w for w in range(1, 16) if not dot(w, v)}
        assert set(images) == allowed
        assert len({images.count(w) for w in allowed}) == 1
    return forms


def graph_system(forms):
    # A control of four qubits and two targets of two qubits each.
    # The two parity maps are identity and a cyclic permutation.
    def physical(label):
        a = label & 255
        u = (label >> 8) & 15
        v = label >> 12
        a ^= control_graph(2, u)
        a ^= control_graph(3, ((v << 1) & 15) ^ (v >> 3))
        return a, u, v

    basis = [physical(1 << i) for i in range(16)]
    pairing = [[control_pair(x[0], y[0]) for y in basis] for x in basis]
    for j0, j1 in product(forms, repeat=2):
        rows = [sum(bit << k for k, bit in enumerate(row)) for row in pairing]
        for shift, form in ((8, j0), (12, j1)):
            for i, value in enumerate(form):
                rows[i + shift] ^= value << shift
        assert rank(rows) == 16
        assert all(dot(row, 1 << i) == 0 for i, row in enumerate(rows))
        for shift, form in ((8, j0), (12, j1)):
            for i, value in enumerate(form):
                assert (rows[shift + i] >> shift) & 15 == value
        a = 8 - rank(row >> 8 for row in rows[8:])
        assert a % 2 == 0
    # In dual coordinates, restoring the j-th branch fixes exactly
    # the j-th graph block. Pairings against outside basis elements
    # suffice to test vanishing against their whole linear span.
    for shift in (8, 12):
        mask = 15 << shift
        other = [1 << i for i in range(16) if not ((mask >> i) & 1)]
        for x in range(1 << 16):
            assert all(not dot(z, x) for z in other) == ((x & mask) == x)


def code():
    # b=2, r=1, a one-bit message and a three-bit seed per graph.
    def error(h, u):
        return u | ((field_product(h, u, 0b1011) & 1) << 3)

    for h in range(8):
        errors = [error(h, u) for u in range(8)]
        assert len(set(errors)) == 8
        for m in range(2):
            for e in errors:
                observed = (m << 3) ^ e
                decoded = (observed ^ error(h, observed & 7)) >> 3
                assert decoded == m
    for v in range(16):
        multipliers = [
            Fraction(sum((-1) ** dot(v, error(h, u)) for u in range(8)), 8)
            for h in range(8)
        ]
        assert all(c in (0, 1) for c in multipliers)
        assert sum(c*c for c in multipliers) <= (1 if v else 8)


if __name__ == "__main__":
    extraction()
    graph_system(control_bases())
    code()
    print("vanishing: extraction, bases, graph forms, noise and readout passed")
