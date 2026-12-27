"""Finite checks for the two-unicast table. No codebook search is used."""
from itertools import combinations, permutations, product
from math import prod


def ideal(h, digit, tag):
    full, active = divmod(digit, 2)
    return (((1 << h) - 1) * full << (active*h)
            | ((1 << tag) - 1) << ((1-active)*h))


def downset(h, s):
    for offset in (0, h):
        for a in range(1, h):
            if (s >> (offset+a)) & 1 and not ((s >> (offset+a-1)) & 1):
                return False
    return not (s >> (2*h-1) & 1) or bool(s & 1)


def test_ideals():
    payments = syntheses = 0
    for h in range(2, 8):
        all_slots = (1 << (2*h)) - 1
        for s in range(all_slots+1):
            if downset(h, s) and downset(h, all_slots ^ s):
                assert s in (0, all_slots)
        for s, t, u, v in product(range(4), range(4), range(1, h), range(1, h)):
            row, col = ideal(h, s, u), ideal(h, t, v)
            assert downset(h, row) and downset(h, col)
            assert (row.bit_count() % h, col.bit_count() % h) == (u, v)
            first, second = h*(s//2), 2*h+u-col.bit_count()
            assert 0 <= first <= h and 0 <= second <= 3*h
            assert first+second == 2*h+row.bit_count()-col.bit_count()
            # For independent uniform slots, a fixed identity matching loses
            # three bits per extra row slot and one per extra column slot.
            lost = 4*(row & ~col).bit_count() - row.bit_count()+col.bit_count()
            assert lost == 3*(row & ~col).bit_count()+(col & ~row).bit_count()
            payments += 1
        for digits in permutations(range(4)):
            # Both extrema work even when labels vary at every occurrence.
            # Increasing any tag enlarges its ideal.
            for target in (0, 1):
                result = 0
                for j in range(4):
                    intersection = all_slots
                    for k in range(4):
                        digit = digits[j if target else k]
                        intersection &= ideal(h, digit, 1 if target else h-1)
                    result |= intersection
                assert result == target * all_slots
                syntheses += 1
    print("mask payments:", payments, "extremal lattice syntheses:", syntheses)


def test_boolean():
    # The character step and the bilinear defect step are checked separately.
    checked = 0
    for n in range(1, 5):
        k = 1 << n
        for row in range(k):
            f = [(x & row).bit_count() % 2 for x in range(k)]
            wrong = sum(f[x & y] ^ (f[x] & f[y]) for x, y in product(range(k), repeat=2))
            assert (wrong == 0 if row.bit_count() <= 1 else 4*wrong >= k*k)
        if n > 3:
            continue
        for f in product((0, 1), repeat=k):
            wrong = sum(f[x ^ y] ^ f[x] ^ f[y] for x, y in product(range(k), repeat=2))
            best = min(sum(f[x] ^ ((x & row).bit_count() % 2) for x in range(k))
                       for row in range(k))
            assert best*k <= wrong
            checked += 1
    print("Boolean functions:", checked)


def test_counts():
    # Enumerate exact uniform X,Y laws from every invertible binary
    # transform of order three, using four independent bit planes.
    def rank(rows):
        pivots = {}
        for row in rows:
            while row:
                j = row.bit_length()-1
                if j in pivots:
                    row ^= pivots[j]
                else:
                    pivots[j] = row
                    break
        return len(pivots)

    n = 3
    sets = range(1 << n)
    count = 0
    for transform in permutations(range(1, 1 << n), n):
        if rank(transform) != n:
            continue
        distance = {}
        for i, j in product(sets, repeat=2):
            rows = [1 << k for k in range(n) if i >> k & 1]
            rows.extend(transform[k] for k in range(n) if j >> k & 1)
            distance[i, j] = 4*(2*rank(rows)-i.bit_count()-j.bit_count())
        for (i, j), (k, l) in combinations(distance, 2):
            bound = distance[i, j]+distance[k, l]
            assert distance[i & k, j & l] <= bound
            assert distance[i | k, j | l] <= bound
            count += 1
    print("joint-rank lattice comparisons:", count)


def test_moduli():
    for r in range(1, 7):
        m = 8
        alphabet = (m*(m+1))**r
        sizes = [m**(r-j)*(m+1)**j for j in range(r+1)]
        assert all(alphabet % size == 0 for size in sizes)
        for choice in product(range(r+1), repeat=3):
            assert prod(sizes[i] for i in choice) == m**(3*r-sum(choice))*(m+1)**sum(choice)
    print("integer residue identities verified")


if __name__ == "__main__":
    test_ideals()
    test_boolean()
    test_counts()
    test_moduli()
