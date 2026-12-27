"""Exact entropy and decoding checks for binary-visible.tex."""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod
from random import Random

from check_absolute import conditional, volume
from check_boolean import decode, inverse


def select(word, mask):
    return tuple(x for x, active in zip(word, mask, strict=True) if active)


def opposite(mask):
    return tuple(1 - bit for bit in mask)


def paid_masks(v, u, c, accept, exempt, labels, m, j):
    masks = [[] for _ in range(m)]
    errors = 0
    for bit, hidden, paid, a, free, l in zip(v, u, c, accept, exempt, labels, strict=True):
        mismatch = int(not free and a != (bit ^ hidden))
        errors += mismatch
        for r in range(m):
            k = (r - l) % m
            if paid:
                out = bit
            elif k == 0:
                out = bit * (1 - a)
            elif k <= 2 * j:
                out = mismatch * (bit if k % 2 else 1 - bit)
            else:
                out = 0
            masks[r].append(out)
    return [tuple(row) for row in masks], errors


def conditional_costs():
    rng = Random(142781)
    tests = copy_terms = zero = 0
    for n, j in product(range(1, 7), (2, 3, 6)):
        def bits():
            return tuple(rng.randrange(2) for _ in range(n))

        m = 2 * j + 3
        for _ in range(60):
            size = rng.randint(3, 12)
            v = [bits() for _ in range(size)]
            u = [bits() for _ in range(size)]
            if rng.randrange(3) == 0:
                u = [a[1:] + a[:1] for a in v]
            # Test either the verdict word or a different hidden coordinate.
            h = u if rng.randrange(2) else [bits() for _ in range(size)]
            z, c, a = bits(), bits(), bits()
            free = tuple((1 - bit) * rng.randrange(2) for bit in a)
            labels = [rng.randrange(m) for _ in range(n)]
            deficit = F(2**(size * n), 1) / volume(v)
            dt = joint = extra = F(1)
            for sign in (0, 1):
                zz = opposite(z) if sign else z
                cc = opposite(c) if sign else c
                uz = [select(word, zz) for word in u]
                vc = [select(word, cc) for word in v]
                side = list(zip(vc, uz, strict=True))
                dt *= conditional(vc, uz)
                joint *= conditional(uz, vc)
                paid = [paid_masks(x, y, cc, a, free, labels, m, j)
                        for x, y in zip(v, h, strict=True)]
                terms = list(zip(*(row for row, _ in paid)))
                extra *= prod(conditional(term, side) for term in terms)
                copy_terms += len(terms)
            assert joint <= dt * deficit
            assert 2**(n * size) <= volume(u) * deficit * dt
            f = size * (n - sum(a))
            mis = sum(k for _, k in paid)
            assert extra * (deficit**3 * dt)**j >= 2**(f + (j - 1) * mis)
            tests += 1
            zero += mis == 0
    print("paired mask laws, conditional copy terms, no mismatches", tests, copy_terms, zero)


def actions():
    examples = maps = 0
    for n in range(1, 5):
        for old in product(permutations(range(n)), repeat=2):
            p, r = [], []
            for v in range(n):
                p.extend([5*v, 5*v + 2, 5*old[0][v] + 1, 5*v + 4, 5*old[1][v] + 3])
                r.extend([5*v + (k + 1) % 5 for k in range(5)])
            base, edges, _ = decode(r, p, 5, 2, 0)
            assert base == list(range(0, 5*n, 5))
            assert all(edges[j][5*v] == 5*old[j][v] for v in range(n) for j in range(2))
            for path in ((1, -2, 1), (1, 2, -1, -2), (-2, -1, 2)):
                route = [((p, r)[abs(g)-1] if g > 0 else inverse((p, r)[abs(g)-1]))
                         for g in path]
                reg = tuple(range(5*n))
                for step in reversed(route):
                    src = reg
                    reg = tuple(src[step[t]] for t in range(5*n))
                for v in range(5*n):
                    end = v
                    for step in route:
                        end = step[end]
                    assert reg[v] == end
                    maps += 1
            examples += 1
    print("simulated actions, register endpoints", examples, maps)


def decode_all():
    n, m, j = 3, 16, 6
    p1 = [0, 2, 1]
    perms = [p1, [2, 0, 1]]
    a, exempt = (1, 0, 0), (0, 1, 1)
    choices = list(product(range(2), repeat=n))
    trials = 0
    for gen, sign in product((0, 1), repeat=2):
        count = [0] * m
        for z0 in choices:
            z = opposite(z0) if sign else z0
            c = tuple(z[x] for x in inverse(perms[gen]))
            signs = a if gen == 0 else (0,) * n
            for r0 in range(m):
                labels = [(r0 + 3*t) % m for t in range(n)]
                for v in choices:
                    h = tuple(v[x] ^ b for x, b in zip(p1, a, strict=True))
                    u = tuple(v[x] ^ b for x, b in zip(perms[gen], signs, strict=True))
                    masks, errors = paid_masks(v, h, c, a, exempt, labels, m, j)
                    assert errors == 0
                    known = {perms[gen][t]: u[t] ^ signs[t] for t in range(n) if z[t]}
                    for r in range(m):
                        usable = [t for t in range(n) if c[t] or a[t] or r != labels[t]]
                        if not any(v):
                            count[r] += n - sum(z) + len(usable)
                        for payload in choices:
                            out = tuple(x ^ y for x, y in zip(masks[r], payload, strict=True))
                            assert all((out[t] ^ known.get(t, 0)) == payload[t] for t in usable)
                            trials += 1
        assert all(2*b == len(choices) * (3*n*m - n + sum(a)) for b in count)
    print("perfect payload decodings", trials)


if __name__ == "__main__":
    conditional_costs()
    actions()
    decode_all()
