"""Exhaustive binary examples for symmetric-channel.tex."""

from itertools import product
from fractions import Fraction as Q


def dot(a, b):
    return (a & b).bit_count() & 1


def swap(a, q):
    return (a >> q) | ((a & ((1 << q)-1)) << q)


def check(q):
    # A label has a two-bit prefix followed by m=2q embedded bits.
    keys = range(1 << (2*q))
    targets = range(1 << (2*q+2))
    survival = {}
    for u in targets:
        Etranspose_u = u >> 2
        active = []
        for v in keys:
            total = sum((-1)**(dot(u, a << 2)+dot(v, swap(a, q))) for a in keys)
            assert total in (0, len(keys))
            if total:
                active.append(v)
        assert active == [swap(Etranspose_u, q)]
        survival[u] = active[0]
    includes_nonzero = False
    for u, w in product(targets, repeat=2):
        control = dot(u >> 2, swap(w >> 2, q))
        payload = dot(survival[u], swap(survival[w], q))
        assert (control+payload) % 2 == 0
        includes_nonzero |= bool(control)
    assert includes_nonzero


def rates():
    targets = Q(177,10)
    assert targets - 18 == -Q(3,10)
    assert targets + 1 == Q(187,10)
    assert Q(21,10)/2 > Q(51,50)


if __name__ == "__main__":
    for q in (1, 2, 3):
        check(q)
    rates()
    print("symmetric-channel: hidden-key selection, commutation and rates passed")
