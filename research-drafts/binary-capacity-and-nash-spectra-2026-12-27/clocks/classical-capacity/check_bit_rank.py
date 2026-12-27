"""Finite identities for the assignment and hidden-port proofs in bits.tex."""
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_absolute import conditional


def coupling():
    tests = 0
    for s, q in product(range(1, 9), (4, 5, 8)):
        p = F(1, q)
        for frozen in (False, True):
            law = {}
            for xs in product((0, 1), repeat=s):
                w = p**sum(xs) * (1-p)**(s-sum(xs))
                b = p if frozen else (0 if all(xs) else p/(1-p**s))
                assert 0 <= b <= 1
                law[xs + (0,)] = w*(1-b)
                law[xs + (1,)] = w*b
            assert sum(law.values()) == 1
            assert sum(v for x, v in law.items() if x[-1]) == p
            assert law[(1,)*(s+1)] == (p**(s+1) if frozen else 0)
            assert law[(0,)*(s+1)] >= (1-p)**s*(1-p/(1-p**s)) > 0
            tests += len(law)
    return tests


def xor_pairs():
    cases = 0
    for x, n, active in product(product((0, 1), repeat=2), repeat=3):
        out = [tuple((a ^ sign) if c else b
                     for a, b, c in zip(x, n, active, strict=True))
               for sign in (0, 1)]
        for i in range(2):
            assert (-1)**out[0][i] - (-1)**out[1][i] == 2*active[i]*(-1)**x[i]
        assert sum((-1)**sum(row) for row in out) == 2*(
            all(active)*(-1)**sum(x) + (not any(active))*(-1)**sum(n))
        cases += 1
    return cases


def derivative():
    # Finite difference of conditional entropy after adding a source.
    # Exponentiate by the sample size for exact rational identities.
    rng = Random(811302)
    cases = 0
    for m in range(1, 6):
        for _ in range(40):
            sample = rng.randrange(2, 12)
            side = [rng.randrange(3) for _ in range(sample)]
            sources = [tuple(rng.randrange(2) for _ in range(m))
                       for _ in range(sample)]
            pairs = [tuple(2*b + rng.randrange(2) if rng.randrange(2) else rng.randrange(4)
                           for b in bits) for bits in sources]

            def at(words, subset):
                return [tuple(w[i] for i in subset) for w in words]

            def joint(*parts):
                return list(zip(*parts, strict=True))

            for pick in product((0, 1), repeat=m):
                r = [i for i, c in enumerate(pick) if c]
                x, b = at(pairs, r), at(sources, r)
                sx, sb = joint(side, x, b), joint(side, b)
                for i, selected in enumerate(pick):
                    if selected:
                        continue
                    y, a = at(pairs, [i]), at(sources, [i])
                    diff = (conditional(joint(x, y), joint(sb, a)) /
                            conditional(x, sb))
                    info = conditional(a, sb) / conditional(a, sx)
                    assert diff*info == conditional(y, joint(sx, a))
                    assert info >= 1
                    cases += 1
                # Sum of the mutual informations for all omitted indices.
                rem = [i for i, c in enumerate(pick) if not c]
                lhs = prod(conditional(at(sources, [i]), sb) /
                           conditional(at(sources, [i]), sx) for i in rem)
                assert (lhs * conditional(at(sources, rem), sb) <=
                        2**(len(rem)*sample) * conditional(x, sb))
    return cases


if __name__ == "__main__":
    print("Coupling atoms, signed pairs, derivative terms",
          coupling(), xor_pairs(), derivative())
