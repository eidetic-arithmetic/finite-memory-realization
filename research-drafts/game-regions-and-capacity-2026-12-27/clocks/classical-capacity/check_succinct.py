"""Finite checks of the two counting arguments in succinct.tex."""

from itertools import product
from random import Random
from fractions import Fraction


def upward(start, stop):
    """Walk from start to stop by taking low bits first."""
    while start < stop:
        d = (stop - start) & -(stop - start)
        yield start, start + d
        start += d


def check_congestion(n):
    """Bound first-leg congestion even if matching ends are allowed to repeat."""
    maxima = {}
    for start in range(n):
        counts = {}
        for end in range(start + 1, n):
            for edge in upward(start, end):
                counts[edge] = counts.get(edge, 0) + 1
            for edge, count in counts.items():
                # Counts include each integer midpoint (start,...,end).
                share = Fraction(count, end - start + 1)
                for_starts = maxima.setdefault(edge, {})
                for_starts[start] = max(for_starts.get(start, 0), share)
    worst = max(sum(shares.values()) for shares in maxima.values())
    assert worst <= 2
    return worst


def check_deletions(n):
    """Compute the exact minimum number of deletions for two labels and two data."""
    def good(x, y):
        return x // 2 < y // 2 or x == y

    worst = Fraction(0)
    for word in product(range(4), repeat=n):
        length = [1] * n
        bad = 0
        for i in range(n):
            for j in range(i):
                if good(word[j], word[i]):
                    length[i] = max(length[i], length[j] + 1)
                elif not (i - j) & (i - j - 1):
                    bad += 1
        deletes = n - max(length)
        assert deletes <= 8 * bad
        if bad:
            worst = max(worst, Fraction(deletes, bad))
    return worst


def check_rows(m, width, noise, rng):
    """Directly round a noisy action on 2^m rows of the given width."""
    rows = 1 << m
    size = rows * width
    flips = [[v ^ (width << j) for v in range(size)] for j in range(m)]
    labels = [v // width for v in range(size)]
    for _ in range(noise):
        x = rng.choice(flips)
        a, b = rng.sample(range(size), 2)
        x[a], x[b] = x[b], x[a]
        labels[rng.randrange(size)] = rng.randrange(rows)
    errors = 0
    for j, x in enumerate(flips):
        for v in range(size):
            errors += (labels[x[v]] ^ labels[v] ^ (1 << j)).bit_count()
            errors += x[x[v]] != v
            for y in flips[:j]:
                errors += x[y[v]] != y[x[v]]
    fibers = [[v for v in range(size) if labels[v] == a] for a in range(rows)]

    def shift(h, v):
        for j, x in enumerate(flips):
            if h & (1 << j):
                v = x[v]
        return v

    def score(a):
        missed = failed = 0
        for v in fibers[a]:
            for b in range(rows):
                target = shift(a ^ b, v)
                missed += labels[target] != b
                for j, x in enumerate(flips):
                    failed += x[target] != shift(a ^ b ^ (1 << j), v)
        return missed + failed + rows * abs(len(fibers[a]) - width)

    scores = [score(a) for a in range(rows)]
    assert sum(scores) <= rows * (m + 3) * errors
    a = min(range(rows), key=scores.__getitem__)
    mapping = [None] * size
    for b in range(rows):
        for w, v in enumerate(fibers[a][:width]):
            target = shift(a ^ b, v)
            if labels[target] == b:
                mapping[b * width + w] = target
    remaining = iter(sorted(set(range(size)) - set(mapping)))
    mapping = [next(remaining) if x is None else x for x in mapping]
    assert sorted(mapping) == list(range(size))
    changed = sum(labels[v] != i // width for i, v in enumerate(mapping))
    assert changed <= (m + 3) * errors
    for j, x in enumerate(flips):
        changed = sum(x[v] != mapping[i ^ (width << j)] for i, v in enumerate(mapping))
        assert changed <= 3 * (m + 3) * errors


if __name__ == "__main__":
    print("Largest one-leg load at length 32", check_congestion(32))
    print("Largest deletion ratio over 4^7 arrays", check_deletions(7))
    rng = Random(8021)
    for m in range(1, 6):
        for noise in (0, 1, 4):
            check_rows(m, 32, noise, rng)
    print("Passed 15 finite address repairs")
