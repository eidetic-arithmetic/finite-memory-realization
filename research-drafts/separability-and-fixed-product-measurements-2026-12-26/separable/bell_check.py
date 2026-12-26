"""Exact finite tests for bell.tex. Run with leancap-run python3 -B."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def projection():
    # Two q=2 labels, three indices per position, threshold one plus.
    # Walsh expansion in unnormalized coordinates.
    basis = list(product(range(3), repeat=2))
    bits = list(product(range(2), repeat=2))
    phase = {(s, b): (-1)**sum(i*j for i, j in zip(s, b))
             for s in bits for b in bits}

    def project(a):
        trans = {(i, s): sum(phase[s, b]*a.get((i, b), 0) for b in bits)
                 for i in basis for s in bits}
        out = {}
        for s in bits:
            for i in basis:
                # Index averaging in all plus positions.
                ok = [j for j in basis if all(i[p] == j[p] or s[p] == 0
                                              for p in range(2))]
                out[i, s] = F(sum(trans[j, s] for j in ok), len(ok)) if 0 in s else F(0)
        result = {(i, b): sum(phase[s, b]*out[i, s] for s in bits)/4
                  for i in basis for b in bits}
        assert all(sum(result[i, b]**2 for b in bits) ==
                   sum(out[i, s]**2 for s in bits)/4 for i in basis)
        for s in bits:
            if 0 in s:
                pos = s.index(0)
                weights = [sum(out[i, s]**2 for i in basis if i[pos] == t)
                           for t in range(3)]
                assert len(set(weights)) == 1
        return result

    cols = {x: project({x: 1}) for x in product(basis, bits)}
    assert all(cols[x][y] == cols[y][x] for x, y in product(cols, repeat=2))
    assert all(project(v) == v for v in cols.values())
    for row in product(range(2), repeat=3):
        a = {(i, (row[i[0]], row[i[1]])): 1 for i in basis}
        assert sum(x*x for x in project(a).values()) == F(27, 4)
    for seed in range(23):
        a = {x: (j*j+seed*j-2*seed) % 11-5 for j, x in enumerate(cols)}
        z = project(a)
        ns = sum(t*t for t in a.values())
        nz = sum(t*t for t in z.values())
        tv = sum(abs(F(a[x]**2, ns)-z[x]**2/nz) for x in cols)/2
        assert tv*tv <= 1-nz/ns
    print("Projection columns, honest rows and arbitrary couplings:", len(cols), 8, 23)


def crossing():
    # Antiferromagnetic odd cycle. Uniform marked indices may be deleted adversarially.
    n = 5
    assignments = list(product(range(2), repeat=n))
    for u, v in product(assignments, repeat=2):
        viol = sum(u[i] == u[(i+1) % n] for i in range(n))
        unequal = sum(a != b for a, b in zip(u, v))
        directed = sum(u[i] == v[(i+1) % n] for i in range(n))
        assert directed >= viol-2*unequal
        assert 3*max(unequal, directed) >= viol >= 1
    # Marked pair always in the radius-one neighborhood in the worst case.
    lists = list(product(range(n), repeat=2))
    for i, j in product(range(2), repeat=2):
        for row in lists:
            spoiled = sum((row[i]-col[j]) % n in (0, 1, n-1) for col in lists)
            assert n*spoiled == 3*len(lists)
    # Four parties, one marked position each. All distinct edge pairs,
    # including those sharing an endpoint.
    edges = list(combinations(range(4), 2))
    second = Counter()
    for u in product(range(n), repeat=4):
        near = [(i, j) for i, j in edges if (u[i]-u[j]) % n in (0, 1, n-1)]
        second.update(product(near, repeat=2))
    for e, f in product(edges, repeat=2):
        assert F(second[e, f], n**4) == F(3, n)**(1 if e == f else 2)
    print("Assignment pairs, adversarial deletions and moment entries:",
          len(assignments)**2, 4*len(lists), len(second))


def moments():
    # Odd half-slice functional on seven signs. A mass assignment with
    # sum of the seven signs zero is impossible. The low-degree
    # moment matrix is nevertheless positive.
    n, level = 7, 3
    def choose(x, k):
        return prod((x-i)/(i+1) for i in range(k))

    def value(count):
        return sum(F((-2)**j * comb(count, j), comb(n, j))*choose(F(n, 2), j)
                   for j in range(count+1))
    y = [value(i) for i in range(n+1)]
    assert y[0] == 1 and n*y[0]+n*(n-1)*y[2] == 0
    chars = [x for x in range(1 << n) if x.bit_count() <= level]
    gram = [[y[(a ^ b).bit_count()] for a in chars] for b in chars]
    rank = 0
    for i, row in enumerate(gram):
        assert row[i] >= 0
        if row[i] == 0:
            assert not any(row)
            continue
        rank += 1
        for j in range(i+1, len(gram)):
            if gram[j][i]:
                gram[j] = [a-gram[j][i]*b/row[i] for a, b in zip(gram[j], row)]

    basis = list(product(range(n), repeat=level))
    def char(u):
        a = 0
        for i in u:
            a ^= 1 << i
        return a
    assert all(char(u) in chars for u in basis)
    entries = {u+v: y[(char(u) ^ char(v)).bit_count()]/n**level
               for u, v in product(basis, repeat=2)}
    assert sum(entries[u+u] for u in basis) == 1
    for u, a in entries.items():
        # All adjacent swaps generate the full symmetric group on six indices.
        for j in range(2*level-1):
            v = u[:j]+(u[j+1], u[j])+u[j+2:]
            assert a == entries[v]
    print("Positive character Gram order and rank, symmetric entries:",
          len(chars), rank, len(entries))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    projection()
    crossing()
    moments()
