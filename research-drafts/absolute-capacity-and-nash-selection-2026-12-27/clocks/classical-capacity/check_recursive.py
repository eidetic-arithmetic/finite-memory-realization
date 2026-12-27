"""Finite arithmetic checks for the all-subset unicast induction.

Use complete price grids in low dimensions, sample weak prices too,
and condition on small independent books with correlated coordinates.
"""
from itertools import chain, combinations, product
from random import Random

from check_absolute import conditional, volume


def subsets(items):
    return list(chain.from_iterable(combinations(items, k)
                                    for k in range(1, len(items) + 1)))


def spacing():
    rng = Random(71197)
    tests = excluded = usable = 0
    for n in range(2, 7):
        users = range(n)
        sets = subsets(users)
        q = 2
        c = 16 * n * q * q
        b = 16 * n * c
        gap, delta, envelope, radius = 512, 5, 9, 10
        h = gap * c
        # Prices in units 1/(2*b), with the controller at index zero.
        choices = (0, 1, 2, 2 * b, 4 * b, 2 * b * b, 4 * b * b)
        data = {s: {i: rng.randint(-radius, radius) for i in s} for s in sets}
        floor = delta - h

        def components(s):
            if len(s) == 1:
                return [delta if i in s else floor for i in users]
            return [data[s][i] - (len(s) - 1) * gap if i in s else floor for i in users]

        modes = {s: components(s) for s in sets}

        def value(s):
            return sum(x * y for x, y in zip(prices, modes[s], strict=True))

        grid = (product(choices, repeat=n) if n < 5 else
                (tuple(rng.choice(choices) for _ in users) for _ in range(5000)))
        for prices in grid:
            if max(prices) == 0:
                continue
            positive = tuple(i for i in users if prices[i])
            vals = {s: value(s) for s in sets}
            best = max(vals.values())
            for s, val in vals.items():
                if val != best:
                    continue
                assert all(i in s for i in users if prices[i] == max(prices))
                assert all(prices[i] for i in s)
                if min(prices[i] for i in positive) * q ** 2 >= max(prices):
                    assert s == positive
                if prices[0] * b <= max(prices[1:]):
                    assert 0 not in s
                if prices[0] >= b * max(prices[1:]):
                    assert s == (0,)
            tests += 1
            if (prices[0] == 0 or max(prices[1:]) > b * prices[0]
                    or max(prices[1:]) * b < prices[0]):
                continue
            for s in sets:
                if 0 not in s or len(s) < 2:
                    continue
                if prices[s[1]] * b >= prices[0]:
                    usable += 1
                    continue
                crude = [floor if i not in s else (delta if i == 0 else envelope)
                         - (len(s) - 1) * gap for i in users]
                assert sum(prices[i] * crude[i] for i in users) < vals[(0,) + s[2:]]
                excluded += 1
    print("prices, unusable comparisons, usable cases", tests, excluded, usable)


def information(x, a):
    return volume(a) / conditional(a, x)


def conditional_information(x, a, y):
    return conditional(a, y) / conditional(a, list(zip(x, y, strict=True)))


def dependent_books():
    rng = Random(38934)
    tests = main = 0
    for n in range(1, 6):
        for _ in range(100):
            # 0 off, 1 first payer, 2 second payer, 3 controller alone
            roles = [rng.randrange(4) for _ in range(n)]
            books = [[tuple(rng.randrange(32) for _ in range(n))
                      for _ in range(rng.randint(2, 5))] for _ in range(3)]
            all_words = list(product(*books))
            x, z, y = [list(row) for row in zip(*all_words)]
            w1, w2 = [[tuple(a & 3 for a in u) for u in law] for law in (x, z)]
            conditions = list(zip(w1, w2, y, strict=True))
            for own, other, array in ((x, z, w1), (z, x, w2)):
                off, active = [], []
                for a, d, t in zip(own, other, y, strict=True):
                    off.append(tuple((a[i] >> 2) ^ d[i] for i in range(n)
                                     if roles[i] == 0))
                    active.append(tuple((a[i] * t[i]) % 7 for i in range(n)
                                        if roles[i] != 0))
                visible = list(zip(off, array, active, strict=True))
                assert conditional_information(own, visible, y) <= (
                    information(own, off) * volume(array) * conditional(active, conditions))
                tests += 1
            parts = [[tuple((a[i] >> (t[i] % 2)) & 1 for i in range(n)
                            if roles[i] != 3) for a, t in zip(arr, y, strict=True)]
                     for arr in (w1, w2)]
            sums = [tuple(a ^ b for a, b in zip(p, q, strict=True))
                    for p, q in zip(*parts, strict=True)]
            raw = [[tuple((a[i] + t[i]) % 5 for i in range(n) if roles[i] == j)
                    for a, t in zip(data, y, strict=True)] for j, data in enumerate((x, z), 1)]
            masks = conditional(sums, y)
            assert all(masks >= conditional(piece, y) for piece in parts)
            assert conditional(list(zip(sums, *raw, strict=True)), y) >= (
                masks * conditional(raw[0], conditions) * conditional(raw[1], conditions))
            main += 1
    print("off-mode comparisons, controller subtractions", tests, main)


if __name__ == "__main__":
    spacing()
    dependent_books()
