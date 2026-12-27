"""Checks on coincidence removal, conditional data, and projection spacings."""
from fractions import Fraction as F
from itertools import combinations, product
from math import log2
from random import Random


def law(rng, q):
    a = [rng.randrange(32) for _ in range(q)]
    return [v/sum(a) for v in a]


def entropy(p):
    return -sum(x*log2(x) for x in p if x)


def letters():
    tests = 0
    for b in (2, 3, 4, 8, 13, 64, 256):
        q = 2**(8*b)
        for j in range(33):
            z = F(j, 32)
            m = min(2, 1/z) if z else 2
            assert m <= 2
            assert (1+(q-1)*z**b)*(q-1+m)**b <= q**(b+1)
            tests += 1
    rng = Random(553112)
    for b in (2, 3, 6, 12):
        q = 2**(8*b)
        for _ in range(250):
            # Distribute a final atom evenly over all remaining letters.
            p, r = law(rng, 9), law(rng, 9)

            def d(x):
                return 8*b-entropy(x)-x[-1]*log2(q-8)

            match = sum(a*c for a, c in zip(p[:8], r[:8], strict=True)) + p[-1]*r[-1]/(q-8)
            assert match-1/q <= d(p)/b + d(r) + 1e-10
            tests += 1
    print("Coincidence bounds including singular endpoints", tests)


def summation():
    # The product inequality already holds at b=1 and q>=2.
    # Three independent senders, one pair of symbols on every edge.
    rng = Random(713871)
    total = 0
    for q in (2, 3, 4):
        pairs = tuple(product(range(q), repeat=2))
        comparisons = [(i, j, k, 2**((a == c)+(b == e)+(d == f)))
                       for i, (a, b) in enumerate(pairs)
                       for j, (c, d) in enumerate(pairs)
                       for k, (e, f) in enumerate(pairs)]
        for _ in range(40):
            weights = [[rng.randrange(10) for _ in pairs] for _ in range(3)]
            sums = [sum(row) for row in weights]
            numerator = max(weights[0][i]*weights[1][j]*weights[2][k]*(8//m)
                            for i, j, k, m in comparisons)
            assert 8*sums[0]*sums[1]*sums[2] <= numerator*q**6
            total += len(comparisons)
    print("Correlated mark list products", total)


def conditional():
    rng = Random(1750510)
    total = 0
    for _ in range(500):
        # The guesses can be deterministic functions of their own marks.
        # The frequency of the modal guess is measured before any conditioning.
        labels = tuple(product(range(2), repeat=3))
        guesses = [rng.randrange(len(labels)) for _ in labels]
        modes = [rng.randrange(len(labels)) for _ in labels]
        p, r = law(rng, len(labels)), law(rng, len(labels))
        mass = [sum(x for x, y in zip(p, guesses, strict=True) if y == j)
                for j in range(len(labels))]
        sigma = max(range(len(labels)), key=mass.__getitem__)
        changed = loss = actual = fixed = 0
        for i, j in product(range(len(labels)), repeat=2):
            weight = p[i]*r[j]
            label = modes[j]
            assert label == sigma or mass[label] <= 0.5+1e-14
            changed += weight*(label != sigma)
            loss += weight*(guesses[i] != label)
            for u, v, bit, proposed in zip(labels[i], labels[j], labels[label],
                                            labels[sigma], strict=True):
                actual += weight*(u == v)*bit
                fixed += weight*(u == v)*proposed
                total += 1
        assert loss+1e-10 >= changed/2
        assert abs(actual-fixed) <= 3*changed+1e-10
    print("Guess changes under private marks", total)


def lift_and_prices():
    rng = Random(869810)
    tests = 0
    for r, q in product(range(2, 6), (1, 3, 20)):
        users = tuple(range(r))
        c = 16*r*q*q
        b = 16*r*c
        d, delta, overhead = 7, 177, 31
        base = 16*(d+overhead+delta+9)+1
        h = c*base
        u = 2*r*b*d+1
        sets = [s for k in range(1, r+1) for s in combinations(users, k)]
        bodies = {}
        for s in sets:
            a = [rng.randint(-d, d) for _ in users]
            a1 = [rng.randint(x, d) for x in a]
            bodies[s] = (a, a1)
        for price in product((0, 1, q*q, b*q*q), repeat=r):
            support = tuple(i for i in users if price[i])
            if not support:
                continue
            for bit in (0, 1):
                def score(s):
                    return sum(price[i]*(delta-h if i not in s else
                               delta if len(s) == 1 else bodies[s][bit][i]-(len(s)-1)*base)
                               for i in users)

                best = max(map(score, sets))
                for s in sets:
                    if score(s) == best:
                        assert all(i in s for i in users if price[i] == max(price))
                        assert all(price[i] > 0 for i in s)
                        if max(price) <= q*q*min(price[i] for i in support):
                            assert s == support
                        if max(price[1:]) >= b*price[0]:
                            assert 0 not in s
                        if price[0] >= b*max(price[1:]):
                            assert s == (0,)
                    if 0 in s and price[0] and max(price) <= b*price[0]:
                        low, high = [sum(price[i]*point[i] for i in s)
                                     for point in bodies[s]]
                        assert max(low, high-(1-bit)*u*price[0]) == (high if bit else low)
                    tests += 1
    print("Lift, weak prices, and winner comparisons", tests)


if __name__ == "__main__":
    letters()
    summation()
    conditional()
    lift_and_prices()
