"""Finite selector comparison, graph cores and exact weighted tests."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from random import Random

from check_graph import independent, powerset


def induction():
    checked = 0
    for q, s, i, j in product(range(2, 9), (1, 2, 3, 5), range(1, 5), range(5, 9)):
        h, r, x = i**s, j**s, F(i, j)
        for k in range(1, q+1):
            a = 1-F(k, q)*(1-x)
            b = F(q-1)/(q-x)
            tr = (r*a**s-h)/(1-a**s)
            th = (r-h)/(1-b**s)
            if s == 1:
                assert tr == F(q-k, k)*r
                assert th == q*r-h
            for l in (0, tr, th, 2*max(tr, th)):
                rev = max(l+h, a**s*(l+r))
                hid = max(l+h, b**s*l+r)
                # Including both exact maximizers avoids any grid argument.
                for t in (F(0), F(1, 4), F(1, 2), F(3, 4), x, b*x, F(1)):
                    weight = 1-F(k, q)*(1-t)
                    value = weight**s*(l+(min(r, h/t**s) if t else r))
                    assert value <= rev
                    weight = 1-F(1, q)*(1-t)
                    assert weight**s*l+(min(r, h*(weight/t)**s) if t else r) <= hid
                    checked += 2
    print("Exact weighted endpoint comparisons", checked)


def graph_tests():
    results = 0
    for n in range(1, 6):
        vertices = set(range(n))
        for edges in powerset(combinations(vertices, 2)):
            star = [{j for j in vertices if tuple(sorted((i, j))) in edges} for i in vertices]

            def neighbours(subset):
                return set().union(*(star[i] for i in subset))

            s = max((set(x) for x in powerset(vertices) if not neighbours(x).intersection(x)),
                    key=lambda x: len(x)-len(neighbours(x)))
            t = neighbours(s)
            mate = next(z for z in permutations(s, len(t)) if all(
                b in star[a] for a, b in zip(t, z, strict=True)))
            core = vertices - s - t
            assert any(all(y in star[x] for x, y in zip(core, perm, strict=True))
                       for perm in permutations(core))
            reduced = {tuple(sorted(pair)) for pair in zip(t, mate, strict=True)}
            reduced.update((i, j) for i, j in edges if i in core and j in core)
            assert reduced <= set(edges)
            assert len(s)-len(t) == n-2*len(t)-len(core)
            if n > 4:
                continue

            def alpha2(graph):
                cliques = [{('p', x)} for x in vertices]
                for edge in graph:
                    i, j = edge
                    cliques[i].add(edge)
                    cliques[j].add(edge)
                return independent([set(product(u, v)) for u, v in product(cliques, repeat=2)])

            assert alpha2(edges) == alpha2(reduced)
            results += 1
    print("Strong-square identities and matching checks through 5 vertices", results)


def hidden():
    rng = Random(142964)
    tests = laws = 0
    for q, r, n in ((2, 3, 3), (3, 3, 2), (2, 4, 2)):
        for _ in range(20):
            rows = [tuple(rng.randrange(r) for _ in range(r)) for x in range(q)]

            @lru_cache(None)
            def beta(first):
                k = len(next(iter(first)))
                return independent([{tuple(rows[x][v] for x, v in zip(a, b, strict=True))
                                     for a in first} for b in product(range(r), repeat=k)])

            alpha = [beta(frozenset(product(range(q), repeat=i))) for i in range(n+1)]
            l = sum(len(set(row)) for row in rows)-alpha[1]
            assert l > 0
            full = q**n*sum(comb(n, i)*l**(n-i)*a for i, a in enumerate(alpha))
            all_sites = tuple(powerset(range(n)))
            for a in powerset(product(range(q), repeat=n)):
                if not a:
                    continue
                companion = sum(l**(n-len(z))*beta(frozenset(
                    tuple(word[i] for i in z) for word in a)) for z in all_sites)
                assert len(a)*companion <= full
                tests += 1
            laws += 1
    print("Hidden tables, all first books", laws, tests)


if __name__ == "__main__":
    induction()
    graph_tests()
    hidden()
