"""Testing suffix families, tensor bounds, and linear observations."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_graph import independent, powerset


def robust():
    total = 0
    rng = Random(39286)
    for reveal in (False, True):
        for q, r in ((2, 3), (3, 2), (3, 3)):
            for _ in range(6):
                raw = [[rng.randrange(4) for _ in range(r)] for _ in range(q)]
                f = [[(x if reveal else None, w) for w in row] for x, row in enumerate(raw)]
                for a in powerset(product(range(q), repeat=2)):
                    if not a:
                        continue
                    u = {j for _, j in a}
                    full = {(i, j) for j in u for i in range(q)}
                    ts = {tuple(i for i, y in a if y == j) for j in u}
                    images = {t: [{f[x][v] for x in t} for v in range(r)] for t in ts}

                    def common(v, w):
                        return all(images[t][v] & images[t1][w] for t, t1 in
                                   product(ts, repeat=2) if not reveal or t == t1)

                    if not all(common(v, v) for v in range(r)):
                        continue
                    suffix = independent([{f[y][w] for y in u} for w in range(r)])

                    def outputs(v, w, first):
                        return {(f[x][v], f[y][w]) for x, y in first}

                    for clique in powerset(range(r)):
                        if clique and all(common(*e) for e in combinations(clique, 2)):
                            count = independent([outputs(v, w, a)
                                                 for v, w in product(clique, range(r))])
                            assert count <= suffix
                            total += 1
                    if all(common(v, w) or not ({row[v] for row in f} & {row[w] for row in f})
                           for v, w in combinations(range(r), 2)):
                        sizes = [independent([outputs(v, w, book)
                                              for v, w in product(range(r), repeat=2)])
                                 for book in (a, full)]
                        assert sizes[0] == sizes[1]
                        total += 1
    print("Actual suffix restrictions and complete graphs of compatible pairs", total)


def tensor():
    total = 0
    for sizes in ((1, 2, 6), (2, 2, 4), (3, 6, 30), (2, 3, 5)):
        words = tuple(product(range(3), repeat=2))
        for l, den in product((0, 1, 3, 19), (1, 2, 3)):
            rhs = max(sum(min(F(1), F(d, m)**den) for d in sizes)*(l+m)**den
                      for m in sizes)
            for a in powerset(words):
                if a:
                    companion = (l*l + l*sum(min(sizes[v[j]] for v in a) for j in range(2))
                                 + min(sizes[x]*sizes[y] for x, y in a))
                    assert len(a)*companion**den <= rhs**2
                    total += 1
    print("Rank tensor checks with mixed integers", total)


def observations():
    tested = 0
    for p in (2, 3, 5, 7):
        alphabet = tuple(product(range(p), repeat=2))
        # Lines of q-1 distinct slopes along with one full observation.
        for slopes in powerset(range(p)):
            if not slopes or len(slopes) >= p:
                continue
            u = next(i for i in range(p) if i not in slopes)
            for field in ([(x, x*u % p) for x in range(p)], alphabet):
                for slope in slopes:
                    assert len({(y-slope*x) % p for x, y in field}) == p
                    tested += 1
    for word in product(range(3), repeat=3):
        # One field sees the first two levels. The other sees only the last.
        if sorted(word) != [0, 1, 2]:
            continue
        code = [(bits, (a,)*3) for bits in product(range(2), repeat=3)
                if sum(bits) % 2 == 0 for a in range(3)]
        for tags in product(range(2), repeat=3):
            shortened = [(b, t) for b, t in code if
                         all(tag or b[i] == t[i] == 0 for i, tag in enumerate(tags))]
            assert 6**3*len(shortened) >= len(code)*6**sum(tags)
            images = {
                tuple((b[i], t[i])[:word[i]] if tag else None for i, tag in enumerate(tags))
                for b, t in shortened
            }
            assert len(images) == len(shortened)
            tested += len(images)
    print("Simultaneous linear observations and shortened mixed codes", tested)


if __name__ == "__main__":
    robust()
    tensor()
    observations()
