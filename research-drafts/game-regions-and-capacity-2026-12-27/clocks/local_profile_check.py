"""Finite arithmetic tests for local-profile.tex."""
from fractions import Fraction as Q
from itertools import product, permutations


def slots():
    a = 8
    roots = a**4
    count = 0
    for digits in product(range(a), repeat=4):
        z = 0
        for level in reversed(range(4)):
            num = digits[level]*(roots >> level)+2*z
            assert num % a == 0
            z = num // a
            assert z <= roots >> level
        assert Q(z, roots) == sum(Q(d, a**(i+1)) for i, d in enumerate(digits))
        count += 1
    print("exact slot recurrences:", count)


def clip(x):
    return min(2, max(-2, x))


def clips():
    count = 0
    for current in range(-48, 49):
        for digit in range(-112, 113):
            q, u = Q(current, 16), Q(digit, 16)
            nxt = 8*q-u
            if nxt >= -2:
                assert u+clip(nxt) <= 8*clip(q)
                count += 1
    print("passing signed steps:", count)


def signed_images():
    count = 0
    for p, signs, coefficients in product(permutations(range(4)),
                                           product((-1, 1), repeat=4),
                                           product((0, 1), repeat=4)):
        if any(signs[p[j]] != signs[j] or p[p[j]] != j for j in range(4)):
            continue
        if any(coefficients[p[j]] != coefficients[j] for j in range(4)):
            continue
        chosen = [(p[j], signs[j]) if coefficients[j] else (j, 1)
                  for j in range(4)]
        for j, (k, v) in enumerate(chosen):
            assert chosen[k] == (j, v)
        count += 1
    print("controlled involutions:", count)


if __name__ == "__main__":
    slots()
    clips()
    signed_images()
