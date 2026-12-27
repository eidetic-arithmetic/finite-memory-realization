"""Joint masks, flags, and the whole two-corner support of the binary table."""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod
from random import Random

from check_absolute import conditional, volume
from check_bit_bases import all_flags, masks


def ordinary_flags():
    a = 4*224
    patterns = [tuple(value for value in masks(*flag) for _ in range(4))
                for flag in all_flags()]
    patterns.extend(tuple(i % 4 == j for i in range(a)) for j in range(4))
    for x, y in permutations(patterns, 2):
        assert any(b and not c for b, c in zip(x, y, strict=True))
    assert all(F(sum(p), a) == (F(3, 7) if i < 18 else F(1, 4))
               for i, p in enumerate(patterns))
    for i in range(a):
        (time,) = [j for j, p in enumerate(patterns[18:]) if p[i]]
        assert time == i % 4
    print("Incomparable flags, rows", len(patterns), a)


def restrict(words, sites):
    return [tuple(w[i] for i in sorted(sites)) for w in words]


def conditional_masks():
    rng = Random(718241)
    cases = costs = 0
    for n in range(1, 7):
        for _ in range(100):
            size, q, m = rng.randrange(2, 11), rng.choice((2, 4, 8)), rng.randrange(2, 6)
            def digits(length, base):
                return tuple(rng.randrange(base) for _ in range(length))
            words = [digits(2*n, 2) for _ in range(size)]
            a = set(range(n))
            av = volume(restrict(words, a))
            deficit = F(2**(n*size), 1) / av
            left = {i for i in a if rng.randrange(2)}
            zero = {i for i in left if rng.randrange(2)}
            colours = digits(n, q)
            claims = list(zip(digits(n, q), digits(n, q), strict=True))
            weight = F(1)
            for l, r in product(range(q), repeat=2):
                z = {i for i in a if colours[i] == (l if i in left else r)}
                c = {i+n for i in a if claims[i] == (l, r)}
                zv = restrict(words, z)
                weight *= volume(zv)
                charge = conditional(restrict(words, c), zv)
                p = zero - z
                if not p:
                    continue
                copy = digits(n, m)
                assigned = [{i for i in p if copy[i] == j} for j in range(m)]
                actual = prod(volume(restrict(words, z | c | group)) for group in assigned)
                assert actual*deficit >= (volume(zv)**m
                                          * charge**(m-1) * 2**(len(p)*size))
                costs += 1
            assert weight >= av**q
            cases += 1
    print("Conditional mask laws, nonempty extra charge tests", cases, costs)


def supports():
    count = 0
    delta, rho = F(1, 4), F(3, 7)
    for q, m, w in product((8, 16, 32, 128), (8, 17, 64, 111), range(21)):
        penalty = rho/q+(1-F(1, q))*(1-F(w, 20))/(7*m)
        critical = penalty/(rho-delta)
        assert F(2, q) < critical < 1
        assert rho > penalty
        for s, a in product((0, F(2, q), critical, F(1, 2), 1, 2), range(21)):
            price = max(s*delta, s*rho-penalty)
            assert price == (s*delta if s <= critical else s*rho-penalty)
            assert a*(s*rho-penalty)+(20-a)*s*delta <= 20*price
            count += 1
    print("Exact support comparisons", count)


if __name__ == "__main__":
    ordinary_flags()
    conditional_masks()
    supports()
