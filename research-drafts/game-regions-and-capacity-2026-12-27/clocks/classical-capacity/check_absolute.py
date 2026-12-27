"""Exact tests of Lemma 11.3 on dependent words and finite product laws.

The base channel has first inputs x,y in Z/k, observed in separate
projections. The second input is (g,z) with public g and remaining output
((x+z+g) mod k, (y-g) mod k). The conditional output entropy equals
H(x,y), so Hbar(x,y) + H(g) + 2n log k - H(output | g,z) <= n log(d1 k^2).
Taking x=y uniform and all second inputs gives the zero-error corner.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random


def volume(words):
    """2^(N H), where the list of N words is sampled uniformly with repeats."""
    n = len(words)
    return Fraction(n**n, prod(c**c for c in Counter(words).values()))


def conditional(words, side):
    return volume(list(zip(words, side, strict=True))) / volume(side)


def indicator_volume(q, d):
    """2^(q f_d(1/q))."""
    return Fraction(q**q * (d - 1), (q - 1)**(q - 1))


def encode(letter1, letter2, r, k):
    s1, data1 = letter1
    s2, data2, digits = letter2
    public, mixed = [], []
    for (x, y), (g, z, j, u, l, w) in zip(data1, data2, strict=True):
        g_r = g if s2 == r else (u if j == r else 0)
        public.append(g_r)
        mixed.append(k * ((x + z + g_r) % k) + ((y - g_r) % k)
                     if s1 == r else (w if l == r else 0))
    guard = ((digits[0] == r) ^ (s1 == r),) + tuple(
        d == r and s1 == s2 for d in digits[1:])
    return tuple(public), tuple(mixed), guard


def projections(word, r, index):
    return tuple(tuple(pair[index] for pair in data) if s == r else None
                 for s, data in word)


def exact_test(rng, q, k, d1, n, m, rare):
    d2 = k * k
    t = 2 + m * (2 + (d1 - 1).bit_length() + (d2 - 1).bit_length())
    preferred = [rng.randrange(q) for _ in range(n)]

    def draw_sender(v, second):
        s = preferred[v] if rng.random() < rare else rng.randrange(q)
        if not second:
            return s, tuple((rng.randrange(k), rng.randrange(k)) for _ in range(m))
        choices = [r for r in range(q) if r != s]
        fields = tuple((rng.randrange(d1), rng.randrange(k),
                        rng.choice(choices), rng.randrange(1, d1),
                        rng.choice(choices), rng.randrange(1, d2)) for _ in range(m))
        return s, fields, tuple(rng.randrange(q) for _ in range(t+1))

    # Each sender's word can have arbitrary internal dependence.
    users = [[tuple(draw_sender(v, second) for v in range(n))
              for _ in range(rng.randint(3, 8))] for second in (False, True)]
    cases = list(product(*users))
    N = len(cases)
    delta = sum(a[0] != b[0] for pair in cases for a, b in zip(*pair))
    public_bound = mixed_bound = guard_bound = total = Fraction(1)
    second = [pair[1] for pair in cases]
    for r in range(q):
        selectors = [tuple(s == r for s, _ in a) for a, _ in cases]
        chosen = sum(sum(flags) for flags in selectors)
        outputs = [tuple(encode(a, b, r, k) for a, b in zip(*pair)) for pair in cases]
        inactive, mixed, guards = [], [], []
        for out, flags, word in zip(outputs, selectors, second):
            inactive.append(tuple(item[0] for item, on in zip(out, flags) if not on))
            mixed.append(tuple(item[1] for item in out))
            guards.append(tuple(item[2] for item in out))
            for item, flag, b in zip(out, flags, word):
                assert item[2][0] ^ (b[2][0] == r) == flag
        h_off = conditional(inactive, selectors)
        h_mix = volume(mixed)
        h_guard = volume(guards)
        public_bound *= h_off
        mixed_bound *= h_mix
        guard_bound *= h_guard
        # Weights 2/3 and 1/3 for the first projections.
        i1_cubed = prod(volume([projections(a, r, side) for a, _ in cases])
                        for side in (0, 0, 1))
        i2 = volume(outputs) / conditional(outputs, second)
        assert i1_cubed * i2**3 <= (d1**(m * chosen) * h_off * h_mix * h_guard)**3
        total *= i1_cubed * i2**3

    terms = [indicator_volume(q - 1, d)**(m*n*N) for d in (d1, d2)]
    tangent = [((q - 2) * (d - 1))**(m*delta) for d in (d1, d2)]
    guards = indicator_volume(q, 2)**((t + 1)*n*N)
    assert public_bound <= terms[0] * tangent[0]
    assert mixed_bound <= d2**(m*n*N) * terms[1] * tangent[1]
    assert guard_bound * (q - 1)**((t - 2)*delta) <= guards
    assert total <= ((d1*d2)**(m*n*N) * prod(terms) * guards)**3


def check_off_words():
    # In a fixed interval any inactive copy sees the desired off law.
    checked = 0
    for q, d in product(range(3, 9), range(2, 12)):
        for s in range(q):
            for r in range(q):
                if s == r:
                    continue
                values = [x if j == r else 0 for j in range(q) if j != s
                          for x in range(1, d)]
                assert volume(values) == indicator_volume(q - 1, d)**(d - 1)
                checked += 1
    return checked


if __name__ == '__main__':
    rng = Random(201103)
    samples = 0
    for q, (k, d1), n, m, rare in product(
            (3, 4, 6), ((2, 2), (3, 5)), (2, 3), (1, 2), (0, 0.5, 0.9, 1)):
        for _ in range(3):
            exact_test(rng, q, k, d1, n, m, rare)
            samples += 1
    print('Addressed output laws', check_off_words(), 'correlated block pairs', samples)
