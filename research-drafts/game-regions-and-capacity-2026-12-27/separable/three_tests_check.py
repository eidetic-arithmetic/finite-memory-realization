"""Exact finite diagnostics for three-tests.tex. Only Python 3 required."""
from fractions import Fraction as F
from itertools import permutations, product
from math import isqrt


def chains():
    seen = set()
    for h in (0, 4, 9):
        for n in range(7):
            for u in product('01', repeat=n):
                m = int("1" + "0" * h + "1" + "".join(u) + "1", 2)
                assert m not in seen
                seen.add(m)
                for j in range(1, 15):
                    index = m << j
                    odd = index // (index & -index)
                    assert odd == m
                    s = bin(odd)[3:-1].lstrip("0")
                    assert s[0] == "1" and tuple(s[1:]) == u
    # First terminal branch propagates to the start. A low finite value
    # breaks a positive finite search, a witness breaks a negative tracial one.
    outcomes = set()
    for decision, finite_high, no_witness in product((None, "+", "-"),
                                                       (False, True), (False, True)):
        if decision is None:
            branch = "-" if finite_high else "+" if no_witness else None
            if branch == "-" and finite_high:
                continue
            if branch == "+" and no_witness:
                continue
            outcomes.add((False, True))
        else:
            outcomes.add((decision == "+", decision == "+"))
    assert outcomes == {(False, False), (False, True), (True, True)}
    return len(seen)


def root(x):
    y = F(isqrt(x.numerator), isqrt(x.denominator))
    assert y * y == x
    return y


def basis(c, s, perm):
    assert c * c + s * s == 1
    x = [(c, 0, s, 0), (0, c, 0, s), (-s, 0, c, 0), (0, -s, 0, c)]
    return [x[i] for i in perm]


def inner(v, w):
    return sum(a * b for a, b in zip(v, w))


def bit_error(x, y):
    # tau(P_a Q_b) = <v_a,w_b>^2 / 4. For one bit,
    # sum these overlaps over unequal bit values.
    return sum(inner(v, w)**2 * bin(a ^ b).count("1") / 4
               for a, v in enumerate(x) for b, w in enumerate(y))


def data():
    p = list(permutations(range(4)))
    bases = [basis(c, s, z) for c, s in ((F(1), F(0)), (F(3, 5), F(4, 5)),
                                         (F(5, 13), F(12, 13))) for z in p]
    assert any(0 < abs(inner(bases[0][0], v)) < 1 for v in bases[24])
    tested = 0
    for x, y in product(bases[:5], bases):
        lost = [1 - inner(v, w) ** 2 for v, w in zip(x, y)]
        one = sum(root(t) / 2 for t in lost)
        two = sum(t / 2 for t in lost)
        assert one ** 2 <= 2 * two <= 4 * bit_error(x, y)
        tested += 1
    # Targets for the two bits can come from different bases.
    def against(x, targets):
        return sum(inner(v, w)**2 / 4
                   for h, y in enumerate(targets)
                   for a, v in enumerate(x) for b, w in enumerate(y)
                   if (a ^ b) & (1 << h))

    for i in range(36):
        rows = [bases[(i + j * 13) % len(bases)] for j in range(7)]
        targets = bases[i], bases[35 + i]
        costs = [against(x, targets) for x in rows]
        chosen = rows[costs.index(min(costs))]
        assert sum(bit_error(x, chosen) for x in rows) <= 4 * sum(costs)
    return tested


if __name__ == "__main__":
    print(chains(), "odd parts, three outcomes,", data(), "partition comparisons, 36 selections")
