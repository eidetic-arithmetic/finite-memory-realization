"""Exact finite identities supporting the one-sided transfer."""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from functools import reduce
from operator import and_, or_


def bits(h):
    return (1 << h)-1


DIGITS = list(product(range(2), repeat=3))


def ideal(h, b, c, tag):
    return ((b*bits(h)) << (c*h)) | (bits(tag) << ((1-c)*h))


def pair(h, digit, u):
    b, c, z = digit
    tag = 4*(u-1)+2*c+z+1
    assert 1 <= tag and 3*tag < h
    return ideal(h, b, c, tag), ideal(h, 1-b, z, h-tag)


def arrangement(first, second):
    rows = []
    if first:
        for c in range(2):
            rows.append([(1, c, z) for z in range(2)]*6)
    if second:
        for z in range(2):
            rows.append([(0, c, z) for c in range(2)]*6)
    if first != second:
        spare = [d for d in DIGITS if d[0] == second]
        rows.extend([DIGITS + spare for _ in range(6)])
    else:
        for i in range(8-len(rows)):
            rows.append(DIGITS + DIGITS[4*(i % 2):4*(i % 2)+4])
    assert len(rows) == 8 and all(len(row) == 12 for row in rows)
    assert Counter(d for row in rows for d in row) == Counter({d: 12 for d in DIGITS})
    return rows


def check_pairs():
    count = 0
    for h in (25, 31, 40):
        seen = {}
        for digit, u in product(DIGITS, (1, 2)):
            cells = pair(h, digit, u)
            assert sum(cell.bit_count() for cell in cells) == 2*h
            for i, cell in enumerate(cells):
                state = i, digit, u, cell
                assert seen.setdefault(cell.bit_count(), state) == state
                if (cell >> h) & (1 << (h-1)):
                    assert cell & 1
        for wanted in product(range(2), repeat=2):
            rows = arrangement(*wanted)
            for component, target in enumerate(wanted):
                for outer in (or_, and_):
                    def extreme(d):
                        return outer(*(pair(h, d, u)[component] for u in (1, 2)))
                    outcome = reduce(or_, (reduce(and_, map(extreme, row)) for row in rows))
                    assert outcome == target * bits(2*h)
                    count += 1
    return count


def rank(vs):
    basis = {0}
    for v in vs:
        basis |= {a ^ v for a in basis}
    return len(basis).bit_length()-1


def check_unions():
    # For each triple of binary linear forms, the selection is uniformly
    # one of two arbitrary masks. All calculations are integer.
    count = 0
    for forms in product(range(4), repeat=3):
        f = [m.bit_count()-rank(forms[i] for i in range(3) if (m >> i) & 1)
             for m in range(8)]
        for z in range(8):
            for m, n in combinations_with_replacement(range(8), 2):
                masks = (m & ~z, n & ~z)
                probs = Counter({0: 1})
                for a in range(1, 5):
                    updated = Counter()
                    for x, p in probs.items():
                        for y in masks:
                            updated[x | y] += p
                    probs = updated
                    loss = 0
                    for c in (m, n):
                        for t, p in probs.items():
                            for u, q in probs.items():
                                loss += p*q*(f[c]-f[c & (z | (t & u))])
                    assert a*loss <= 2*f[7]*2**(2*a+1)
                    count += 1
    return count


def check_audit():
    # Test transfer of both digit shares, a prefix bit and a local key.
    count = 0
    for perm in permutations(range(2)):
        inv = [perm.index(v) for v in range(2)]
        for a, b in product(range(8), repeat=2):
            g0, g1 = [a, b], [b ^ 3, a ^ 5]
            s = [g0[i]^g1[i] for i in range(2)]
            z, l = [0, 1], [2, 0]
            for color in product(range(3), repeat=2):
                choices = [[g0[inv[v]], g1[inv[v]], z[perm[v]], (l[v]+color[v]) % 3]
                           for v in range(2)]
                for v in range(2):
                    assert choices[perm[v]][0] ^ choices[perm[v]][1] == s[v]
                    public = [(perm[v], 0, g0[v]), (perm[v], 1, g1[v]),
                              (inv[v], 2, z[v]), (v, 3, (l[v]+color[v]) % 3)]
                    for j in range(4):
                        target = perm[v] if j < 2 else (inv[v] if j == 2 else v)
                        assert public[j] == (target, j, choices[target][j])
                count += 1
    return count


def check_cosets():
    count = 0
    for m in range(2, 17):
        group = m*(m+1)
        for size in (m, m+1):
            quotient = group // size
            for data, noise in product(range(quotient), range(size)):
                assert ((data + quotient*noise) % group) % quotient == data
                count += 1
    return count


if __name__ == "__main__":
    print("Extremal paired-cell syntheses", check_pairs())
    print("Two independent union tests", check_unions())
    print("Symbolic audit transfers", check_audit())
    print("Coset decodings", check_cosets())
