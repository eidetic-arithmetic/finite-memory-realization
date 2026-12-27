"""Exact checks of the geometric clock and synchronous conversion."""
from fractions import Fraction as F
from itertools import product


def finite_clock(b, length):
    words = list(product(range(b), repeat=length))
    masses = dict.fromkeys(words, F(0))
    count = 0
    for i in range(b):
        image = set()
        for w in words:
            v = ((w[-1]-i) % b,) + w[:-1]
            assert v not in image
            image.add(v)
            if w[-1] == i:
                assert v[0] == 0
                if any(w):
                    t = next(j for j, d in enumerate(w) if d)
                    assert all(d == 0 for d in v[:t+1])
                    assert t+1 == length or v[t+1] != 0
                    count += 1
    E = {w: F(w[0] != 0) for w in words}
    for t in range(length+4):
        assert sum(E.values())/len(words) == F(b-1, b**(t+1))
        for w in words:
            masses[w] += E[w]
            assert masses[w] <= 1
        nxt = dict.fromkeys(words, F(0))
        for w in words:
            nxt[(0,)+w[:-1]] += E[w]/b
        E = nxt
    assert (sum(masses.values())/len(words)
            == 1-F(1, b**(length+4)))
    return count


def signed_row(l):
    # Explicit matrix entry for |+><+| D |-><-|.
    labels = list(product([0, 1], repeat=l))
    d = len(labels)
    diagonal = {u: sum(j*bit for j, bit in enumerate(u, start=1))
                for u in labels}
    signed = sum((-1)**u[0]*diagonal[u] for u in labels)
    for v in labels:
        entry = sum(F(1, d)*diagonal[u]*F((-1)**(u[0]+v[0]), d)
                    for u in labels)
        assert d**2*entry == (-1)**v[0]*signed
    return d


def waiting():
    count = 0
    for b in (4, 8, 23):
        for e in range(12):
            h = F(1, 13**(e+1))
            C = 123**(e+1)
            cost = 1+C+h**-2
            m = 1
            while cost > 2**m * F(1, 2**e):
                m += 1
            assert F(2, b)**m * cost <= F(1, 2**e)
            errors = [F((t*17) % 13, 200) for t in range(m)]
            mass = cost
            for err in errors:
                mass = F(2, b)*mass + err
            assert mass <= F(1, 2**e) + sum(errors)
            count += 1
    return count


if __name__ == "__main__":
    clock = sum(finite_clock(b, l) for b, l in [(4, 5), (5, 3), (8, 3)])
    row = sum(signed_row(l) for l in range(1, 6))
    print(clock, "time steps,", row, "row entries,", waiting(), "delays checked.")
