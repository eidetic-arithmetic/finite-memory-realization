"""Finite rational checks for public-outcomes.tex."""

from fractions import Fraction as Q
from itertools import product, combinations
from collections import Counter


def check_markers():
    paths = 0
    for n in range(1, 10):
        kept = Counter()
        for choices in product(range(3), repeat=n):
            paths += 1
            marked = None
            for j, choice in enumerate(choices):
                if choice == 2 or (marked is not None and choice == 1):
                    break
                if choice == 1:
                    marked = j
            else:
                if marked is not None:
                    kept[marked] += 1
        assert kept == Counter(range(n))
        assert sum(kept.values()) + 1 == n + 1
        assert Q(n+1, 2*3**n) <= 1
    return paths


def check_batch():
    b, r, big = Q(1, 2), Q(1, 16), Q(16)
    good, bad = (b-r, b+r), (Q(0), Q(1))
    count = 0
    for n in range(1, 7):
        for zs in product(good+bad, repeat=n):
            us, vs = [], []
            for z in zs:
                p, q = (1, 1) if z in good else (1, 2)
                us.append(big**(-p-q))
                vs.append((big**(-2*p)+big**(-2*q))/2)
            joint = split = Q(1, 2*3**n)
            for u, v in zip(us, vs):
                joint *= u
                split *= v
            stop = n*joint+split
            earned = (joint*sum(zs)+split*b)/stop
            false = sum(z in bad for z in zs)
            assert split/joint >= (big/2)**false
            if not false:
                assert earned == (sum(zs)+b)/(n+1)
            else:
                assert false*Q(1, 2)/(false+split/joint) <= r
            assert b-r <= earned <= b+r
            count += 1
    return count


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def sphere(y):
    square = dot(y, y)
    return tuple(2*x/(1+square) for x in y) + ((1-square)/(1+square),)


def check_codes():
    count = 0
    for dim in range(2, 6):
        delta = Q(1, (4*dim)**2)
        vectors = [sphere(y) for y in product([Q(0), Q(1, 2), Q(1)], repeat=dim-1)]
        assert all(dot(v, v) == 1 for v in vectors)
        assert Q(1, 4) < 1-4*delta
        for u, v in combinations(vectors, 2):
            assert dot(u, v) <= 1-8*delta
            count += 1
    return count


if __name__ == "__main__":
    print(f"Checked {check_markers()} marking paths, {check_batch()} batches, "
          f"and {check_codes()} pairs of spherical code points.")
