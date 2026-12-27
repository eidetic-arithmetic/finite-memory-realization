"""Exact finite checks for multicast.tex. Entropies use formal logs of primes."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product


def add(a, b, scalar=1):
    result = a.copy()
    for prime, exponent in b.items():
        result[prime] += scalar*exponent
    return Counter({p: v for p, v in result.items() if v})


def log_integer(n):
    assert n > 0
    result = Counter()
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] += 1
            n //= p
        p += 1
    if n > 1:
        result[n] += 1
    return result


def entropy(counts):
    total = sum(counts.values())
    h = log_integer(total)
    for count in counts.values():
        h = add(h, log_integer(count), -Q(count, total))
    return h


def vectors(m):
    return tuple(product(range(2), repeat=m))


def noisy_cube(m, perm):
    counts = Counter()
    for x in vectors(m):
        y = tuple(x[perm[j]] for j in range(m))
        for noise in vectors(2*m):
            counts[tuple(a ^ e for a, e in zip(x+y, noise))] += 3**(2*m-sum(noise))
    return counts


def sign_test():
    # Each full masked observation. Both retention probabilities are 1/2.
    total = 0
    channel_entropy = entropy({0: 5, 1: 3})
    c = add(log_integer(2), channel_entropy, -1)
    for perm in permutations(range(3)):
        counts = noisy_cube(3, perm)
        h_total = Counter()
        for mask in vectors(6):
            obs = Counter()
            for value, weight in counts.items():
                obs[tuple(v for v, keep in zip(value, mask) if keep)] += weight
            pairs = sum(mask[3+j] * mask[perm[j]] for j in range(3))
            assert entropy(obs) == add(log_integer(2**sum(mask)), c, -pairs)
            h_total = add(h_total, entropy(obs), Q(1, 64))
            total += 1
        # Add both retention flags, five extra bits, and gated fresh trits and quints.
        full = add(h_total, log_integer(2**(7*3)))
        full = add(full, log_integer(5**5 * 3**3), Q(3, 32))
        assert full == Counter({2: Q(3*17, 2)})
    print("mask entropies, including exact entropy adjustment:", total)


def payment_test():
    rates = [Q(i, 8) for i in range(9)]
    for u, v in product(rates, repeat=2):
        seen = sum(Q(1, 64) for i, j in product(range(8), repeat=2)
                   if i < u*8 or j < v*8)
        pay = seen + (1-u+u*u/2) + (1-v+v*v/2)
        assert pay == 2 + (u-v)**2/2
    print("table prices:", len(rates)**2)


def path_test():
    count = 0
    # The end of a word acts first. Negative indices denote inverse generators.
    for a, b in product(permutations(range(3)), repeat=2):
        actions = {1: a, 2: b, -1: tuple(a.index(i) for i in range(3)),
                   -2: tuple(b.index(i) for i in range(3))}
        words = [()]
        colors = {(): tuple(range(3))}
        for length in range(1, 5):
            for prefix in tuple(w for w in words if len(w) == length-1):
                for s in actions:
                    word = prefix+(s,)
                    words.append(word)
                    colors[word] = tuple(colors[prefix][i] for i in actions[s])
                    row, col = ((word, prefix) if s > 0 else (prefix, word))
                    for v in range(3):
                        assert colors[row][v] == colors[col][actions[abs(s)][v]]
                        count += 1
    print("table incidences:", count)


if __name__ == "__main__":
    sign_test()
    payment_test()
    path_test()
