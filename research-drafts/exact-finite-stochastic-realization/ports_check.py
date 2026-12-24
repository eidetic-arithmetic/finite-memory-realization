"""Enumerate the observable moments of connected port tests and verify two rivals."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod


def moments(ports, channels, budget):
    # Empty tuple = a class draw with no sampled port. Repeated labels cost again.
    labels = [s for n in range(ports+1)
              for s in combinations_with_replacement(range(channels), n)]

    def extend(prefix, start, cost):
        if prefix:
            slack = [ports-len(s) for s in prefix]
            if len(prefix) == 1 or min(slack) >= 1 and sum(slack) >= 2*len(prefix)-2:
                yield cost, prefix
            if min(slack) == 0:
                return
        for j in range(start, len(labels)):
            new = cost+1+len(labels[j])
            if new > budget:
                break
            yield from extend(prefix+(labels[j],), j, new)

    yield from extend((), 0, 0)


def independent(ports, n):
    """Enumerate the degree capacities of all labelled trees from their Prüfer words."""
    if n == 1:
        return [(ports,)]
    return {tuple(ports-1-order.count(i) for i in range(n))
            for order in product(range(n), repeat=n-2)}


def verify_trees():
    count = 0
    for n in range(1, 7):
        for p in range(1, 7):
            residual = independent(p, n)
            for uses in combinations_with_replacement(range(p+1), n):
                legal = n == 1 or max(uses) < p and sum(uses) <= n*(p-2)+2
                actual = any(all(k <= r for k, r in zip(uses, cap)) for cap in residual)
                assert legal == actual
                count += 1
    print(count, "capacity profiles agree with exhaustive tree search.")


def square(ports, channels, eps=F(1, 50), last_sign=1):
    # The one-channel case uses the first column only. It then has repeated means.
    signs = list(product([-1, 1], repeat=2))
    q = [tuple(F(1, 2)+eps*s for s in z[:channels]) for z in signs]
    c, d = F(3, 5), F(4, 5)
    mat = [[(1+(c*x-d*y)*a+(d*x+c*y)*b+last_sign*x*y*a*b)/4 for a, b in signs]
           for x, y in signs]
    assert all(sum(r) == 1 for r in mat)
    assert all(sum(a*b for a, b in zip(r, s)) == (i == j)
               for i, r in enumerate(mat) for j, s in enumerate(mat))

    def rotate(vals):
        return [sum(u*v for u, v in zip(row, vals)) for row in mat]

    # Build the actual correlated port law on binary strings and check its masses.
    laws = {}
    for bits in product((0, 1), repeat=channels*ports):
        masses = [prod(v[j%channels] if bit else 1-v[j%channels]
                       for j, bit in enumerate(bits)) for v in q]
        laws[bits] = rotate(masses)
    assert all(t > 0 for row in laws.values() for t in row)
    assert all(sum(row) == 1 for row in zip(*laws.values()))
    target, rival = {}, {}
    for n in range(ports+1):
        for a in combinations_with_replacement(range(channels), n):
            target[a] = [prod((v[i] for i in a), start=F(1)) for v in q]
            values = [v for b, v in laws.items()
                      if all(b[channels*j+i] for j, i in enumerate(a))]
            rival[a] = [sum(col) for col in zip(*values)]
            assert rival[a] == rotate(target[a])
    return target, rival


def probability(table, pattern):
    return sum(prod(table[s][i] for s in pattern) for i in range(4))/4**len(pattern)


def verify_rivals():
    for channels, first in [(2, 7), (1, 8)]:
        target, rival = square(4, channels)
        ok = Counter()
        differences = []
        for cost, pattern in moments(4, channels, first):
            gap = probability(target, pattern)-probability(rival, pattern)
            if gap:
                assert cost == first
                differences.append((gap, pattern))
            else:
                ok[cost] += 1
        assert differences
        print(f"{channels} channel(s), identical on {sum(ok[k] for k in range(first))} "
              f"patterns through {first-1}. At {first}, {len(differences)} differ.")
        print("First discrepancy", differences[0])
    eps = F(1, 50)
    target, rival = square(4, 2, eps, -1)
    maxima = [max(abs(probability(target, p)-probability(rival, p))
                  for _, p in moments(4, 2, b)) for b in (6, 7)]
    assert maxima == [0, eps**4*F(24, 25)/16]
    print("Sharp seven-call error on changing the last sign", maxima[1])


if __name__ == "__main__":
    verify_trees()
    verify_rivals()
