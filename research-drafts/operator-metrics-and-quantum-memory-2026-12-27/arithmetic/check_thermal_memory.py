"""Exact local checks for thermal-memory.tex, with integer energy bins."""
from fractions import Fraction as F
from itertools import product
from math import prod


def check_variation():
    # V = I - 2 v v^T/(v^T v) includes nonzero diagonal entries.
    v = (2, 1, -3, 7, 4, 1)
    scale = sum(x*x for x in v)
    n = len(v)
    matrix = [[int(i == j) - F(2*v[i]*v[j], scale)
               for j in range(n)] for i in range(n)]
    for i, j in product(range(n), repeat=2):
        assert sum(matrix[i][k]*matrix[k][j] for k in range(n)) == int(i == j)

    def mean(sqrt_r):
        return sum(matrix[i][j]**2 * sqrt_r[i]*sqrt_r[j]
                   for i, j in product(range(n), repeat=2))

    cases = 0
    for base in range(2, 7):
        x = [F(1, base**i) for i in range(n)]
        initial = mean(x)
        for j in range(n):
            for inc in [F(1, 100000), F(1, 11), F(1, 2)]:
                y = x.copy()
                y[j] += inc
                increase = mean(y)-initial
                row = sum(x[k]*matrix[j][k]**2 for k in range(n))
                assert increase == 2*inc*row + inc**2*matrix[j][j]**2
                eps = y[j]**2-x[j]**2
                assert increase >= eps*row/y[j]
                cases += 1
    return cases


def act(mask, index, create):
    if bool(mask & (1 << index)) == create:
        return None
    sign = (-1)**((mask & ((1 << index)-1)).bit_count())
    return mask ^ (1 << index), sign


def pair(mask, first, second):
    a = act(mask, *second)
    if a is None:
        return None, 0
    b = act(a[0], *first)
    if b is None:
        return None, 0
    return b[0], a[1]*b[1]


def check_modes(shift):
    # Frequencies are units of a, giving even or odd positive integers.
    freq = [shift+2*j for j in range(11)]
    n = len(freq)
    cut = 42
    energies = [sum(freq[j] for j in range(n) if s & (1 << j))
                for s in range(1 << n)]
    counts = [1]+[0]*cut
    for w in freq:
        for k in range(cut, w-1, -1):
            counts[k] += counts[k-w]
    assert counts == [energies.count(e) for e in range(cut+1)]
    vacuum = 0
    cases = 0
    for s in range(1 << n):
        if energies[s] > cut:
            continue
        state = vacuum
        for i in reversed(range(n)):
            if s & (1 << i):
                state, sign = act(state, i, True)
                assert sign == 1 and energies[state] <= cut
        assert state == s
        for i in range(n):
            t, _ = act(s, i, not bool(s & (1 << i)))
            assert abs(energies[s]-energies[t]) == freq[i]
        for i, j in product(range(n), repeat=2):
            for c, d in product([False, True], repeat=2):
                t, sig = pair(s, (i, c), (j, d))
                u, tau = pair(s, (j, d), (i, c))
                if i == j and c != d:
                    assert sig+tau == 1 and (t == s or u == s)
                else:
                    assert t == u and sig+tau == 0
                cases += 1
    # Thermal normalization and all signs have trace zero except identity.
    powers = [F(1, 3**e) for e in energies]
    assert sum(powers) == prod(1+F(1, 3**w) for w in freq)
    parity = sum((-1)**s.bit_count()*r for s, r in enumerate(powers))
    assert parity == prod(1-F(1, 3**w) for w in freq)
    return sum(counts), cases


def check_leakage():
    # The two-site cutoff uses R tensor R, with individual energies
    # equal to nonnegative integer multiples of log(2), up to the
    # common shift from normalization. Include the shift explicitly.
    exponents = [0, 1, 3, 6, 12, 23, 42, 46]
    weights = [F(1, 2**j) for j in exponents]
    probs = [w/sum(weights) for w in weights]
    levels = range(len(probs))
    cases = 0
    for energy, slack in [(32, 10), (40, 12), (48, 20), (72, 26)]:
        eps = F(1, 2**energy)
        low_cut = eps*2**slack
        high_cut = eps*2**(slack//2)
        for i, j, k in product(levels, repeat=3):
            if probs[j]*probs[k] < low_cut:
                continue
            if probs[i]*probs[k] >= high_cut:
                continue
            assert probs[j] >= low_cut
            assert probs[i]/probs[j] < F(1, 2**(slack//2))
            assert (probs[i]+eps)/probs[j] < F(2, 2**(slack//2))
            cases += 2  # the two possible changed indices
    return cases


if __name__ == "__main__":
    print("single-row variations", check_variation())
    print("two-site leakage entries", check_leakage())
    for start in (1, 2):
        print("first frequency, occupations, relations", start, *check_modes(start))
