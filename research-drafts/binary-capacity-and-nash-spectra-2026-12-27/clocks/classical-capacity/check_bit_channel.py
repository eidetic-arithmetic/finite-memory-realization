"""Finite checks for the four-letter theorem. Use only standard Python."""
from itertools import permutations, product
from random import Random

from check_absolute import conditional, volume


def apply_j(bits):
    out = []
    for i in range(0, len(bits), 2):
        x, y = bits[i:i+2]
        out.extend((y, x ^ y))
    return tuple(out)


def add(*words):
    return tuple(sum(row) % 2 for row in zip(*words, strict=True))


def graph(pair):
    edges = []
    for i in range(len(pair[0])):
        root = 5*i
        edges.extend((root, root + j, 0) for j in range(1, 5))
        edges.extend((root + 2*j + 1, 5*p[i] + 2*j + 2, 0)
                     for j, p in enumerate(pair))
        for j in range(5):
            edges.extend((root+j, root+j, int(k < j))
                         for k in range(4 if j else 3))
    return edges


def decode(pair, edges):
    size = len(pair[0])
    assert len(edges) == 25*size
    star = [[] for _ in range(5*size)]
    for u, v, colour in edges:
        star[u].append((v, colour))
        star[v].append((u, colour))
    red = [sum(c for _, c in s) for s in star]
    kinds = [x//2 for x in red]
    for i, s in enumerate(star):
        assert len(s) == 10 and red[i] == 2*(i % 5)
        assert all(not c or kinds[i] == kinds[v] for v, c in s)
    for j, perm in enumerate(pair):
        for direction in (1, -1):
            a, b = 2*j+1, 2*j+2
            walk = [a, b, 0] if direction == 1 else [b, a, 0]
            for i in range(size):
                x = 5*i
                for t in walk:
                    (x,) = [v for v, col in star[x] if kinds[v] == t and not col]
                assert x == 5*(perm[i] if direction == 1 else perm.index(i))


def truthful():
    rng = Random(28161)
    count = masks = views = 0
    for n in range(1, 5):
        for pair in product(permutations(range(n)), repeat=2):
            edges = graph(pair)
            rng.shuffle(edges)
            edges = [(x, y, c) if rng.randrange(2) else (y, x, c) for x, y, c in edges]
            decode(pair, edges)
            count += 1
            incidence = [(t, i) for i, (x, y, _) in enumerate(edges) for t in (x, y)]
            rng.shuffle(incidence)
            left, right = zip(*incidence, strict=True)
            labels = tuple(rng.randrange(2) for _ in range(5*n)), tuple(c for _, _, c in edges)
            assert 80*n == sum(map(len, labels)) + len(incidence)

            def random_bits(size):
                return tuple(rng.randrange(2) for _ in range(size))

            lv, rv, dv = random_bits(5*n), random_bits(25*n), random_bits(50*n)
            pv = tuple(lv[x] for x in left)
            qv = tuple(rv[x] for x in right)
            ul, ur = labels[0], add(labels[1], rv)
            ud = add(apply_j(add(dv, pv)), apply_j(qv), qv)
            for side, endpoints in enumerate((left, right)):
                if not side:
                    assert ul == labels[0]
                    r = add(ur, labels[1])
                    known = tuple(r[x] for x in right)
                    mixed = add(ud, apply_j(known), known)
                    offset = add(apply_j(mixed), mixed)
                    assert r == rv
                    src = lv
                else:
                    tl, tr, td = add(ul, lv), add(ur, rv), add(ud, dv)
                    assert tr == labels[1]
                    l = add(tl, labels[0])
                    known = tuple(l[x] for x in left)
                    offset = apply_j(add(td, apply_j(known)))
                    assert l == lv
                    src = rv
                assert add(dv, offset) == tuple(src[x] for x in endpoints)
                views += 1
                groups = [[] for _ in src]
                for i, x in enumerate(endpoints):
                    groups[x].append(i)
                for group in groups:
                    rng.shuffle(group)
                for port in zip(*groups, strict=True):
                    for sign in (0, 1):
                        obs = tuple(sign ^ dv[i] for i in port)
                        recovered = tuple(x ^ offset[t] ^ sign for x, t in zip(obs, port, strict=True))
                        assert recovered == src
                        masks += 1
                colour = tuple(rng.randrange(8) for _ in src)
                payload = random_bits(len(dv))
                for a in range(8):
                    # Only the selected vertex bits are disclosed.
                    selected = {x: src[x] for x, c in enumerate(colour) if c == a}
                    masked = tuple(dv[i] ^ payload[i] if x in selected else payload[i]
                                   for i, x in enumerate(endpoints))
                    assert tuple(masked[i] ^ selected[x] ^ offset[i] if x in selected
                                 else masked[i] for i, x in enumerate(endpoints)) == payload
                    masks += 1
    print("Actions, side observations, signed and colour decodings", count, views, masks)


def errors():
    rng = Random(487793)
    tests = mistakes = 0
    for n in range(1, 8):
        for _ in range(180):
            def word():
                return tuple(rng.randrange(2) for _ in range(n))

            size = rng.randrange(2, 11)
            v = [word() for _ in range(size)]
            k = [word() for _ in range(size)]
            labels, j = word(), word()
            ks = [tuple(y[i] for i in range(n) if j[i]) for y in k]
            off = [tuple(x[i] for i in range(n) if not j[i]) for x in v]
            noise = [tuple(1 + x[i] if j[i] and y[i] != labels[i] else 0
                           for i in range(n)) for x, y in zip(v, k, strict=True)]
            bad = sum(b != 0 for row in noise for b in row)
            assert volume(noise) >= volume(ks)
            assert volume(v) <= volume(noise) * 2**(n*size - bad)
            assert volume(v) <= volume(off) * 2**(sum(j)*size)
            assert volume(v) <= volume(k)*conditional(v, k)
            assert volume(k) <= volume(ks)*2**((n-sum(j))*size)
            tests += 1
            mistakes += bad
    print("Mismatch laws, mismatching positions", tests, mistakes)


if __name__ == "__main__":
    truthful()
    errors()
