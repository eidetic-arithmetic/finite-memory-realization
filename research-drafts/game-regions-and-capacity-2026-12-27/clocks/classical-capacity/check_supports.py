"""Exact finite checks of the simultaneous-support and triangle argument."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random


def subsets(group):
    return (frozenset(s) for size in range(len(group) + 1) for s in combinations(group, size))


def bias_test():
    """Count all fair Boolean functions on each multiset up to size four."""
    raw = (F(841, 1000), F(839, 1000), F(843, 1000))
    lists = [(0, 1, 2), (0, 0, 2)]
    special = tuple(F(1, 2) / prod(raw[j] for j in row) for row in lists)
    p = raw + special
    authorized = {row + (3+i,) for i, row in enumerate(lists)}
    count = 0
    for size in range(5):
        for names in combinations_with_replacement(range(len(p)), size):
            den = prod(p[j].denominator for j in names)
            masses = [prod(p[j].numerator if bit else p[j].denominator - p[j].numerator
                           for j, bit in zip(names, pattern))
                      for pattern in product((0, 1), repeat=size)]
            assert sum(masses) == den
            # The all-common point has mass 1/2 on authorized multisets.
            if names in authorized:
                assert 2 * masses[-1] == den
            # Split the powerset in two to count exact subset sums.
            left, right = masses[:len(masses)//2], masses[len(masses)//2:]
            def histogram(values):
                return Counter(sum(x for j, x in enumerate(values) if mask >> j & 1)
                               for mask in range(1 << len(values)))
            first, last = histogram(left), histogram(right)
            fair = sum(m * last[den//2 - w] for w, m in first.items()) if den % 2 == 0 else 0
            assert fair == (2 if names in authorized else 0), (names, fair)
            count += 1
    return count


def moment_test():
    """Reconstruct all atomic flag probabilities and all conditional tests."""
    p, a = F(1, 1000), F(1, 128)
    q = p**4
    names = frozenset(range(7))
    gates = {3, 4, 5, 6}
    forbidden = [frozenset({1, 3}), frozenset({1, 4}), frozenset({1, 6}),
                 frozenset({2, 5})]
    moments, atoms = {}, {}
    for s in subsets(names):
        strength = max(0, len(gates & s) - 1)
        moments[s] = (F(0) if any(b <= s for b in forbidden)
                      else p**len(s) / (1 + q*a)**strength)
    for s in subsets(names):
        atoms[s] = sum((-1)**len(z) * moments[s | z] for z in subsets(names - s))
        assert atoms[s] >= 0 and bool(atoms[s]) == bool(moments[s])
    assert sum(atoms.values()) == 1
    conditional = 0
    for yes in subsets(names):
        assert moments[yes] == sum(v for s, v in atoms.items() if yes <= s)
        for no in subsets(names - yes):
            matching = [(s, v) for s, v in atoms.items() if yes <= s and not no & s and v]
            if not matching:
                continue
            mass = sum(v for s, v in matching)
            for j in names - yes - no:
                assert sum(v for s, v in matching if j in s) < 2*p*mass
                conditional += 1
    return len(atoms), conditional


def partition_test():
    """Sum directly over compatible configurations with overlapping faces."""
    q = F(1, 1000)**4
    a = F(1, 1024)
    price = F(1, 1000)
    p0 = 1 + q*a
    tests = 0
    rng = Random(31)
    for n in (1, 2, 3):
        for faces in range(1, 4):
            # Each face has three independently permuted incidence maps.
            rows = []
            for _ in range(faces):
                endpoints = [rng.sample(range(n), n) for i in range(3)]
                for v in range(n):
                    rows.append(tuple(i*n + endpoints[i][v] for i in range(3)))
            rewards = [price + j * a*a for j in range(len(rows))]
            result = F(0)
            for selected in subsets(range(len(rows))):
                gates = Counter(x for j in selected for x in rows[j])
                moment = prod(p0**(1 - c) for c in gates.values())
                term = moment * prod(q * rewards[j] for j in selected)
                # Each selected gate excludes its preceding row, exactly the
                # same set as its own endpoints after the cyclic permutation.
                preceding = {rows[j][(i-1) % 3] for j in selected for i in range(3)}
                assert preceding == set(gates)
                for ordinary in subsets(set(range(3*n)) - preceding):
                    result += term * (q*a)**len(ordinary)
                    tests += 1
            expect = p0**(3*n) * prod(1 + q*c / p0**3 for c in rewards)
            assert result == expect
    return tests


def volume(values):
    """2^(N H) for an empirical distribution with N samples."""
    n = len(values)
    return F(n**n, prod(v**v for v in Counter(values).values()))


def entropy_test():
    """Check each derivative summand with correlated data by exact arithmetic."""
    rng = Random(113)
    tests = 0
    for n in (3, 5):
        for _ in range(10):
            rows = [(rng.randrange(1 << (n+1)), rng.randrange(1 << n))
                    for _ in range(17)]
            choices = [rng.randrange(1 << (n+1)) for j in range(n)]
            high = rng.randrange(1 << (n+1))

            def joint(targets, positions, rows=rows):
                return volume([(y & targets, x & positions) for x, y in rows])

            for r in range(1 << n):
                j = high
                for t in range(n):
                    if r >> t & 1:
                        j |= choices[t]
                before = joint(r, j) / joint(0, j)
                for t in range(n):
                    if r >> t & 1:
                        continue
                    large = j | choices[t]
                    after = joint(r + (1 << t), large) / joint(0, large)
                    pred = joint(r + (1 << t), large) / joint(r, large)
                    info = (joint(r, j) * joint(0, large)
                            / (joint(0, j) * joint(r, large)))
                    assert after / before == pred / info and info >= 1
                    tests += 1
    return tests


if __name__ == '__main__':
    print('Bias multisets', bias_test())
    print('Atomic patterns and conditional upper bounds', moment_test())
    print('Compatible configurations', partition_test())
    print('Entropy derivative summands', entropy_test())
