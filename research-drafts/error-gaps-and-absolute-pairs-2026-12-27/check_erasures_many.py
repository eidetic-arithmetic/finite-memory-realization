"""Common colours, erasure restrictions and directed independence."""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random


def constants():
    checked = 0
    for r in range(2, 13):
        for l in (32, 128, 256, 1024, 4096, 16384):
            h, length = 4*r*l*l, 128*r*r*l
            k = 8*r*h
            exponent = (l + r.bit_length())*k + length + (h-k//(4*r))*length//(4*r)
            assert exponent < -1
            assert (4*r-1)**(4*r)*2 <= (4*r)**(4*r)
            # Estimate for the number of heavy pairs after averaging over K-sets.
            assert (4*r-1)**2 - 4*r > (4*r-3)*4*r
            assert comb(r, 2)*2*length*l == 64*r*comb(r, 2)*h
            checked += 1
    print("Colouring constants", checked)


def powerset(s):
    return [frozenset(c) for k in range(len(s)+1) for c in combinations(s, k)]


def projection():
    # On each directed graph through four users, allow all the incoming subsets
    # at each listener. Check that maximal independent families depend only on
    # the undirected graph in the pair case.
    checked = 0
    for r in range(2, 5):
        sets = powerset(range(r))
        arcs = [(i, j) for i in range(r) for j in range(r) if j != i]
        for graph in powerset(arcs):
            undirected = {frozenset((i, j)) for i, j in graph}
            for s in sets:
                clean = all(i not in s or j not in s for i, j in graph)
                assert clean == (not any(e <= s for e in undirected))
                checked += 1
    print("Directional projection tests", checked)


def force(box, rectangles, counts):
    # A list with repeats is the multiset of first letters of a message book.
    m = len(rectangles)
    best = [set() for _ in box]
    original = list(map(len, box))
    for rect in rectangles:
        for i, fav in rect.items():
            if 2*m*sum(x in fav for x in box[i]) < len(box[i]):
                best[i].update(fav)
                break
        else:
            for i, fav in rect.items():
                box[i] = [x for x in box[i] if x in fav]
            status = True
            break
    else:
        for i, bad in enumerate(best):
            box[i] = [x for x in box[i] if x not in bad]
        status = False
    for old, new in zip(original, box, strict=True):
        assert len(new)*max(2*m, 2) >= old
    counts[int(status)] += 1
    return status


def restrictions():
    rng = Random(150019)
    counts = Counter()
    # Nonidle letters are 0,...,31. Each test is a mod-two inner product.
    # Six letters include three affine independent directions, hence miss
    # one colour on at most three of the 31 nonzero linear functionals.
    k, r, idle = 6, 4, -1
    colours = [{x: (x & t).bit_count() % 2 for x in range(32)} for t in range(1, 32)]
    choices = [(e, i) for e in powerset(range(r)) if len(e) > 1 for i in sorted(e)]
    for _ in range(640):
        edges = rng.sample(choices, rng.randrange(1, 7))
        box = [rng.choices(rng.sample(range(idle, 32), rng.choice([3, 24, 33])), k=128)
               for _ in range(r)]
        available, fixed, erased = set(range(r)), {}, set()
        while True:
            for i in sorted(available):
                x, n = Counter(box[i]).most_common(1)[0]
                if 2*k*n >= len(box[i]):
                    fixed[i] = x
                    box[i] = [x]*n
                    available.remove(i)
                    counts["atom"] += 1
                    break
            else:
                edge = next(((e, j) for e, j in edges if e <= available), None)
                if edge is None:
                    break
                e, j = edge
                bins = {(t, c) for t in range(31) for c in (0, 1)}
                for i in sorted(e):
                    law = [x for x in box[i] if x != idle]
                    assert k*max(Counter(law).values()) <= len(law)
                    bins &= {(t, c) for t, h in enumerate(colours)
                             for c, v in Counter(h[x] for x in law).items()
                             if 4*r*k*v >= len(law)}
                t, c = min(bins)
                for i in sorted(e):
                    new = [x for x in box[i] if colours[t].get(x) == c]
                    assert 8*r*k*len(new) >= len(box[i])
                    box[i] = new
                erased.add(j)
                available.remove(j)
                counts["listener"] += 1
        assert not any(e <= available for e, _ in edges)
        for i in sorted(available):
            x, n = Counter(box[i]).most_common(1)[0]
            assert 33*n >= len(box[i])
            fixed[i] = x
            box[i] = [x]*n
        for i, a in fixed.items():
            if a == idle:
                continue
            rects = [{v: {x for x in set(box[v]) if h.get(x) == h[a]} for v in e-{i}}
                     for e, j in edges if j == i for h in colours]
            if force(box, rects, counts):
                erased.add(i)
        expected = tuple(idle if i in erased else fixed[i] for i in range(r))
        for word in product(*(set(row) for row in box)):
            assert all(x >= idle for x in word)
            actual = list(word)
            for e, j in edges:
                if all(word[i] != idle for i in e) and any(
                        len({h[word[i]] for i in e}) == 1 for h in colours):
                    actual[j] = idle
            assert tuple(actual) == expected
            counts["word"] += 1
    assert all(counts[key] for key in (0, 1, "word", "atom", "listener"))
    print("First-letter restrictions", dict(counts))


if __name__ == "__main__":
    constants()
    projection()
    restrictions()
