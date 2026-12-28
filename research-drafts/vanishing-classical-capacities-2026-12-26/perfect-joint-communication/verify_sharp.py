"""Exact finite checks for Sharp-Communication.tex. Python 3.10+, no packages."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def rank(rows):
    """Independent high pivots over GF(2)."""
    basis = {}
    for x in rows:
        while x:
            i = x.bit_length() - 1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def kernel(rows, width):
    """A basis of column vectors killed by the given matrix."""
    rows = list(rows)
    pivots = []
    for i in range(width):
        j = next((j for j in range(len(pivots), len(rows)) if rows[j] >> i & 1), None)
        if j is None:
            continue
        z = rows[j]
        rows = [x ^ z if x >> i & 1 else x for x in rows]
        rows[j] = rows[len(pivots)]
        rows[len(pivots)] = z
        pivots.append(i)
    return [(1 << i) + sum(((x >> i) & 1) << j for x, j in zip(rows, pivots))
            for i in range(width) if i not in pivots]


def acting(rows, v):
    return sum(((x & v).bit_count() % 2) << i for i, x in enumerate(rows))


def dot(u, v):
    return (u & v).bit_count() % 2


def restrict(rows, basis):
    return [sum(dot(acting(rows, u), v) << j for j, v in enumerate(basis))
            for u in basis]


def alternating(n):
    pairs = list(combinations(range(n), 2))
    for x in range(1 << len(pairs)):
        rows = [0]*n
        for k, (i, j) in enumerate(pairs):
            if (x >> k) & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        yield rows


def extension():
    """Check Schur lifting including a singular old block, and rectangular loss."""
    trials = 0
    for n in range(4):
        for A in alternating(n):
            ker = kernel(A, n)
            a = n-rank(A)
            assert len(ker) == rank(ker) == a and not any(acting(A, v) for v in ker)
            for cols in product(range(1 << n), repeat=2):
                D = [sum(dot(c, v) << i for i, v in enumerate(ker)) for c in cols]
                r = rank(D)
                space = kernel([acting(cols, v) for v in ker], 2)
                lifts = []
                for y in space:
                    target = (cols[0] if y & 1 else 0) ^ (cols[1] if y & 2 else 0)
                    x = next(i for i in range(1 << n) if acting(A, i) == target)
                    lifts.append(x | y << n)
                for J in alternating(2):
                    whole = [x | acting(cols, 1 << i) << n for i, x in enumerate(A)]
                    whole += [c | z << n for c, z in zip(cols, J)]
                    X = len(space)-rank(restrict(whole, lifts))
                    new = n+2-rank(whole)
                    assert new == a-r+X
                    for mask in range(1 << n):
                        # Coordinates outside mask can contain fixed entries.
                        comp = []
                        for z in ker:
                            if rank([v & mask for v in comp]+[z & mask]) > len(comp):
                                comp.append(z)
                        e = a-len(comp)
                        indices = [1 << j for j in range(n) if not (mask >> j & 1)]
                        nf = len(indices)-rank(restrict(A, indices))
                        assert e <= nf
                        for d in (1, 2):
                            Y = min(d, a-e)-rank([acting(cols[:d], u) for u in comp])
                            assert new <= max(nf, a-d)+X+Y
                    trials += 1
    print(f"Schur lifting and late-row recurrence passed for {trials} extensions.")


def tails():
    """Enumerate exact nullity laws independently of the extension tests."""
    for n in range(7):
        law = Counter(n-rank(A) for A in alternating(n))
        for u in range(n+1):
            assert sum(v for k, v in law.items() if k >= u) << comb(u, 2) <= 4*law.total()
        if n % 2 == 0:
            nonsingular = F(1)
            for i in range(1, n+1, 2):
                nonsingular *= 1-F(1, 1 << i)
            assert F(law[0], law.total()) == nonsingular >= F(1, 3)
    for n, m in product(range(5), repeat=2):
        law = Counter(min(n, m)-rank(rows) for rows in product(range(1 << m), repeat=n))
        for u in range(min(n, m)+1):
            assert sum(v for k, v in law.items() if k >= u) << (u*u) <= 4*law.total()
    print("Exact alternating (order ≤6) and rectangular (up to 4 by 4) rank laws passed.")


class BinaryField:
    def __init__(self, modulus):
        self.order = 1 << (modulus.bit_length()-1)

        @lru_cache(None)
        def multiply(x, y):
            result = 0
            while y:
                if y & 1:
                    result ^= x
                x <<= 1
                if x >= self.order:
                    x ^= modulus
                y >>= 1
            return result
        self.mul = multiply
        self.inv = {x: next(y for y in range(1, self.order) if multiply(x, y) == 1)
                    for x in range(1, self.order)}

    def secant(self, u, v):
        return (None if u[0] == v[0] else
                self.mul(u[1] ^ v[1], self.inv[u[0] ^ v[0]]))

    def relation(self, slopes):
        """All nondegenerate quadrangles normalized by their first edge."""
        tests = 0
        for x in slopes:
            points = []
            for y, z in product(slopes, repeat=2):
                if len({x, y, z}) < 3:
                    continue
                a = self.mul(x ^ z, self.inv[y ^ z])
                c = self.mul(a, y)
                points.append((y, z, (a, c)))
            for (y, z, C), (u, v, D) in combinations(points, 2):
                if y == u or z == v:
                    continue
                w = self.secant(C, D)
                if w not in slopes:
                    continue
                tests += 1
                assert (x, y, z) == (w, v, u)
                left = self.mul(self.mul(y ^ w, x ^ z), u ^ v)
                right = self.mul(self.mul(u ^ w, x ^ v), y ^ z)
                assert left == right
        assert tests
        return tests


def incidence():
    """All alternative lists and every possible four-record prefix, over GF(8)."""
    field = BinaryField(0b1011)
    q, late, spare = field.order, {0, 1, 2}, 3
    directions = late | {spare}
    assert field.relation(directions) == 12
    points = list(product(range(q), repeat=2))
    columns = set(range(q-1))-{spare}  # b=3, K=1.
    early = columns-late

    def value(h, x):
        return field.mul(h[0], x) ^ h[1]

    for x, y in product(columns | {spare}, range(q)):
        line = [h for h in points if value(h, x) == y]
        assert len(line) == q
        required = early if x in early else columns
        for a, c in combinations(line, 2):
            assert field.secant(a, c) == x
            common = {t for t in columns if value(a, t) == value(c, t)}
            assert common == {x} & columns
            for u, v in product(required, repeat=2):
                assert x in directions or (u in early and v in early)

    # A repeated setting is isolated within every later restriction.
    # Search all allowed records and every possible surviving edge. Sets
    # of vertices are represented by the corresponding sets of settings.
    bad = {a: {c for c in points if field.secant(a, c) in directions} for a in points}
    depths = Counter()

    def paths(history, choices):
        assert len(history) <= 4
        depths[len(history)] += 1
        for a in choices:
            if choices-{a}-bad[a]:
                if len(history) == 2 and (field.secant(a, history[0]) ==
                                         field.secant(*history)):
                    continue
                paths(history+[a], choices & bad[a])

    paths([], set(points))
    assert depths[4] and max(depths) == 4
    print("GF(8) incidence, allowed pivot tests, and non-neighbour paths passed.",
          sorted(depths.items()))


def terminal():
    """Test a line and one outsider with arbitrary allocation of the shared signs."""
    rng = Random(6367)
    field = BinaryField(0b100101)
    slopes = list(range(5))
    field.relation(slopes)
    # Use the line c=0 and outsider (0,1). Each other direction occurs once.
    points = [(field.inv[t], 0) for t in slopes if t] + [(0, 1)]
    assert {field.secant(u, v) for u, v in combinations(points, 2)} == set(slopes)
    width, K, d = 4, 2, 2
    forms = [A for A in alternating(width) if rank(A) == width]
    lines = list(product(range(len(points)), range(K)))
    for spare in slopes:
        position = {s: divmod(i, d) for i, s in enumerate(x for x in slopes if x != spare)}
        for _ in range(128):
            chosen = [v for v in lines if rng.randrange(4)]
            rows = []
            for i, (a, k) in enumerate(chosen):
                rows.extend(x << (width*i) for x in rng.choice(forms))
                for j, (c, m) in enumerate(chosen[:i]):
                    if a == c or k != m:
                        continue
                    s = field.secant(points[a], points[c])
                    if s == spare:
                        continue
                    t, z = position[s]
                    if t == k:
                        rows[i*width+z] |= 1 << (j*width+z)
                        rows[j*width+z] |= 1 << (i*width+z)
            assert len(rows)-rank(rows) <= d
    # An affine-plane triangle can fail even at the smallest local block.
    tri = [0]*6
    for a, b in ((0, 1), (2, 3), (4, 5), (1, 2), (3, 4), (5, 0)):
        tri[a] |= 1 << b
        tri[b] |= 1 << a
    assert rank(tri) == 4
    print("Line-plus-outlier restrictions and the nullity-two triangle passed.")


def gram():
    """Exact row counts, interpolation, and the generating-function majorant."""
    for n in range(11):
        for k in range(n+1):
            hist = Counter(len(set(range(k))-set(t)) for t in combinations(range(n), k))
            assert all(hist[u] == comb(k, u)*comb(n-k, u) for u in range(k+1))
        for s, z in product((0, 1, 2, 3), (F(1, 2), F(5, 7), F(11, 12))):
            y = F(1, 2)**s
            actual = sum(z**k*sum(comb(k, u)*comb(n-k, u)*y**u for u in range(k+1))
                         for k in range(n+1))
            relaxed = sum(comb(n, u)*y**u*sum(comb(k, u)*z**k for k in range(u, n+1))
                          for u in range(n+1))
            assert actual <= relaxed <= (1+y*z/(1-z))**n/(1-z)
        for v, s in product(range(-n, n+1), range(4)):
            assert min(1, F(2)**(3*v)) <= F(2)**(s*v)
    print("Exact common-factor Gram row counts and weighted sums passed.")


if __name__ == "__main__":
    extension()
    tails()
    incidence()
    terminal()
    gram()
