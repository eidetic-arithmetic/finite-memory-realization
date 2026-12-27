"""Exact conditional entropies for erasures, marker lists and independent copies."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from check_absolute import volume, conditional


def erasures():
    rng = Random(55848)
    cases = positions = 0
    for n, m in product(range(1, 7), (2, 3, 5, 8)):
        for _ in range(60):
            words = []
            for _ in range(rng.randint(3, 11)):
                a = [rng.randrange(2) for _ in range(n)]
                # Correlate the flag with the data, including the previous bit.
                d = tuple(int(a[i] and not a[i - 1]) for i in range(n))
                if rng.randrange(4) == 0:
                    d = (a[0],) * n
                data = [tuple(0 if d[i] else rng.randrange(1 + j)
                              for i in range(n)) for j in (1, 1, 2)]
                words.append((d, *data))
            d, u, v, pads = zip(*words)
            shifts = [[rng.randrange(k) for _ in range(n)] for k in (2, 3)]
            omit = [rng.randrange(m) for _ in range(n)]
            noisy = []
            for bits, a, b, c in words:
                noisy.append(tuple((a[i], (b[i] ^ shifts[0][i]) if not bits[i] else 0,
                                    (c[i] + shifts[1][i]) % 3 if not bits[i] else 0)
                                   for i in range(n)))
            left = F(1)
            for j in range(m):
                markers = [tuple(int(j != omit[i] and not a[i]) for i in range(n))
                           for a in d]
                left *= volume(list(zip(noisy, markers, strict=True)))
                positions += n
            same = list(zip(u, d, strict=True))
            rhs = ((volume(u) * conditional(v, same)
                    * conditional(pads, list(zip(u, d, v, strict=True)))) ** m
                   * conditional(d, u) ** (m - 1))
            assert left >= rhs
            assert conditional(v, same) * conditional(d, u) >= conditional(v, u)
            assert conditional(d, list(zip(u, v, strict=True))) <= conditional(d, u)
            cases += 1
    print("erasure laws, marker positions", cases, positions)


def copies():
    rng = Random(782901)
    tests = groups = changes = strict = 0
    for n in range(1, 7):
        for _ in range(50):
            xs = [tuple((rng.randrange(2), rng.randrange(2)) for _ in range(n))
                  for _ in range(4)]
            ys = [tuple((rng.randrange(2), rng.randrange(3), rng.randrange(2),
                         rng.randrange(2), rng.randrange(2)) for _ in range(n))
                  for _ in range(5)]
            fixed = []
            for t in range(n):
                options = [y[t][1:3] for y in ys if y[t][0]]
                fixed.append(Counter(options).most_common(1)[0][0] if options else (0, 0))
            all_words = list(product(xs, ys, xs))
            side = [(y, aux) for _, y, aux in all_words]
            for a in range(3):
                times = [t for t in range(n) if fixed[t][0] == a]
                observed, compared, actual_t, virtual_t = [], [], [], []
                loss = 0
                for x, y, aux in all_words:
                    actual, virtual, public, fake = [], [], [], []
                    for t in times:
                        j, s, label, tag, u = y[t]
                        on, data = x[t]
                        clone = aux[t][0]
                        change = not (j and (s, label) == fixed[t] and clone)
                        loss += int(change)
                        public.append(int(j and on and (tag if s == a else s == (a + 1) % 3)))
                        fake.append(int(j and clone and (tag if s == a else s == (a + 1) % 3)))
                        actual.append((data ^ u, label) if j and on and s == a else (0, 0))
                        virtual.append((data ^ (0 if change else u), fixed[t][1])
                                       if on else (0, 0))
                    actual_t.append(tuple(public))
                    virtual_t.append(tuple(fake))
                    observed.append(tuple(actual))
                    compared.append(tuple(virtual))
                assert Counter(actual_t) == Counter(virtual_t)
                assert conditional(compared, side) <= conditional(observed, side) * 4 ** loss
                changes += loss
                groups += 1
                strict += actual_t != virtual_t
            tests += 1
    print("independent-copy laws, group bounds, changes, differing lists",
          tests, groups, changes, strict)


def slopes():
    checks = pad = 0
    for i0, j0, k in product(range(65), range(65), (F(1), F(1, 2), F(1, 1700))):
        i, j = F(i0, 64), F(j0, 64)
        gap = 1 - ((1 - j) * (1 - k * i) + i * j)
        if min(i, j) <= F(1, 2):
            assert gap >= k * (i + j) / 3
        if min(i, j) >= F(1, 2):
            assert gap >= k * (1 - i * j) / 2
        checks += 1
    for e, bits, q in product(range(80), range(80), (1, 2, 16)):
        alpha = F(1, 16 * q)
        assert min(e, bits) - (1 - 2 * alpha) * bits <= 2 * alpha * e
        pad += 1
    print("flag gaps, marker deficit bounds", checks, pad)


if __name__ == "__main__":
    erasures()
    copies()
    slopes()
