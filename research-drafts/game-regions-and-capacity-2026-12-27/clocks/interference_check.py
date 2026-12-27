"""Small integer checks for interference.tex. No optimizer or floating point."""
from collections import Counter
from itertools import combinations, product
from math import comb, prod


def words(m):
    return tuple(product(range(2), repeat=m))


def decoder_identity():
    m = 2
    alphabet = words(m)
    pairs = tuple(product(range(2), range(3)))

    def count(x, y, a, b):
        return sum(r ^ s == i * j for i, j, r, s in zip(x, y, a, b))

    # Every pair of decoders 4 -> 2, 4 -> 3, constant decoders included.
    # Weights specify a correlated encoder conditioned on the two messages.
    weights = {msg: Counter() for msg in pairs}
    for u, v in pairs:
        for h in range(1, 17):
            x = (3 * h + u) % 4
            y = (h * h + v) % 4
            a = alphabet[(x + h) % 4]
            b = alphabet[(v + 2 * h) % 4]
            wins = count(alphabet[x], alphabet[y], a, b)
            weights[u, v][x, y, wins] += h

    checks = 0
    for da in product(range(2), repeat=4):
        for db in product(range(3), repeat=4):
            for k in range(m + 1):
                original = sum(w for (u, v), law in weights.items()
                               for (x, y, s), w in law.items()
                               if da[x] == u and db[y] == v and s >= k)
                reverse = sum(weights[da[x], db[y]][x, y, s]
                              for x, y in product(range(4), repeat=2)
                              for s in range(k, m + 1))
                # Multiplying by message and question counts cancels denominators.
                assert original == reverse
                checks += 1
    return checks


def samples_and_patterns():
    checks = 0
    for m in range(1, 8):
        for pattern in words(m):
            k = sum(pattern)
            leaves = {tuple(s[i] for i in range(m) if pattern[i]) for s in words(m)}
            assert len(leaves) == 2**k
            for j in range(m + 1):
                samples = tuple(combinations(range(m), j))
                winning = sum(all(pattern[i] for i in idx) for idx in samples)
                assert winning == comb(k, j)
                if j <= k:
                    assert winning * prod(m - i for i in range(j)) == (
                        len(samples) * prod(k - i for i in range(j)))
                    assert winning * m**j >= len(samples) * (k - j)**j
                checks += 1
    return checks


if __name__ == "__main__":
    print("decoder identities:", decoder_identity())
    print("pattern and sample identities:", samples_and_patterns())
