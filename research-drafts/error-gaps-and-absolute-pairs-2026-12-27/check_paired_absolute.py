"""Exact checks of the absolute pair construction and the flags at a pure mode."""
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_absolute import volume, indicator_volume


def prefix():
    # Indicator channels on the uniform d-point law. The receiver's law is
    # biased when d>2 and the weighted reference surprisal is constant.
    symbols = tests = 0
    rng = Random(3926719)
    for d, k in product(range(2, 6), (1, 2)):
        words = list(product(range(d), repeat=2*k+1))
        count = len(words)
        target = indicator_volume(d, 2)
        blank = F(d*d, d-1)**d

        def outputs(word):
            for a in range(d):
                bits = tuple(int(x == a) for x in word)
                for copy in (0, 1):
                    yield bits if bits[0] == copy else bits[:1]

        columns = list(zip(*(outputs(w) for w in words), strict=True))
        for i in range(0, len(columns), 2):
            assert volume(columns[i])*volume(columns[i+1]) == target**(2*(k+1)*count//d)
        for w in words:
            ratio = prod(F(d, 1 if b else d-1) for out in outputs(w) for b in out)
            assert ratio == target**(2*(k+1))
            symbols += 1
        for _ in range(32):
            p = rng.randrange(30)
            rows = [tuple(outputs(w)) for w in rng.choices(words, k=p)]
            # Each receiver separately gets its short leaf.
            off = tuple((1-i % 2,) for i in range(2*d))
            rows += [off]*(30-p)
            lhs = prod(volume(col) for col in zip(*rows, strict=True))
            assert lhs <= target**(2*(k+1)*p)*blank**(30-p)
            tests += 1
    print("Prefix surprisals and mixed laws", symbols, tests)


def records():
    rng = Random(610711)
    visits = deletions = terminal = 0
    for _ in range(360):
        n, q, tau = 36, 4, F(3, 10)
        words = []
        for _ in range(2):
            row = rng.choices(range(q+1), k=n)
            words.append([rng.sample(row, n) for _ in range(50)])
        removed = 0
        for g in range(1, q+1):
            current = list(words)
            total = [x[0].count(g) for x in current]
            pos = set(range(n))
            used = d = 0
            while True:
                choice = next(((i, j) for j in sorted(pos) for i in range(2)
                               if sum(w[j] == g for w in current[i]) >= tau*len(current[i])),
                              None)
                if choice is None:
                    break
                i, j = choice
                pos.remove(j)
                prior = prod(map(len, current))
                current[i] = [w for w in current[i] if w[j] == g]
                other = current[1-i]
                agree = 2*sum(w[j] == g for w in other) >= len(other)
                current[1-i] = [w for w in other if (w[j] == g) == agree]
                assert 2*prod(map(len, current)) >= tau*prior
                if agree:
                    # Arbitrary further message restrictions model auxiliary deletion.
                    current = [rng.sample(x, rng.randint(1, len(x))) for x in current]
                    d += 1
                used += 1
            assert d <= min(total)
            assert used <= sum(total)
            for j in pos:
                u, v = (F(sum(w[j] == g for w in x), len(x)) for x in current)
                assert max(u, v) < tau
                assert 2*u*v <= tau*(u+v)
                terminal += 1
            visits += used
            deletions += d
            removed += d
        assert removed <= min(sum(x != 0 for x in row[0]) for row in words)
    assert deletions
    print("Adaptive decisions, auxiliary deletions, rare sites", visits, deletions, terminal)


def slack():
    # Counts at fixed t allow arbitrary correlation between I_t and F_x.
    n = 11
    checked = 0
    for jj in range(n+1):
        for ff in range(n-jj+1):
            for pp, vv in product(range(n+1), repeat=2):
                j, f, p, v = map(lambda i: F(i, n), (jj, ff, pp, vv))
                for dd in range(max(vv-pp, 0), min(vv, n-pp)+1):
                    d = F(dd, n)  # conditional failure included in primary success
                    # d is P(I_t=1, F_x=1) for an experiment of primary
                    # success probability 1-p. In the estimates use p'=1-p.
                    good = 1-p
                    assert 1-good+d >= v
                    b = f+(1-j-f)*max(good, v)+j*(1-good)+j*d
                    assert b >= v
                    if min(good, j) < F(1, 2):
                        assert 3*b >= good+j
                    else:
                        assert 2*b >= 1-j*good
                    checked += 1
    print("Conditional flag inequalities", checked)


if __name__ == "__main__":
    prefix()
    records()
    slack()
