"""Exact finite checks for Sections 8, 9 and 11. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd, isqrt
from random import Random

from verify_sharp import rank

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def weyl():
    """A matrix unit |i><j| under all shifts and phases, even at composite d."""
    count = 0
    for d in range(1, 20):
        for i, j in product(range(d), repeat=2):
            # For an off-diagonal unit the phase sum is the complete sum
            # of the order d/gcd(d,i-j) roots, each repeated gcd(d,i-j) times.
            phases = Counter((b*(i-j)) % d for b in range(d))
            g = gcd(d, i-j)
            assert phases == {k: g for k in range(0, d, g)}
            assert (d//g == 1) == (i == j)
            if i == j:
                assert Counter((a+i) % d for a in range(d)) == {x: 1 for x in range(d)}
            for a, b in product(range(d), repeat=2):
                # Shift and phase followed by their inverse in reverse order.
                u, v = (i+a) % d, (j+a) % d
                assert ((u-a) % d, (v-a) % d) == (i, j)
                assert (b*(i-j) - b*((u-a)-(v-a))) % d == 0
            count += 1
    print(f"Weyl cancellation and phase orbits passed for {count} matrix units.")


def intervals():
    """All small lists up to four labels. The codebook is known at the decoder."""
    tested = set()
    for L in range(2, 34):
        for length in range(1, 5):
            for dims in product(range(1, isqrt(L)+1), repeat=length):
                if sum(t*t for t in dims) > L:
                    continue
                lookup = [(i, k) for i, t in enumerate(dims) for k in range(t*t)]
                off = 0
                for i, t in enumerate(dims):
                    for key in range(t*t):
                        assert lookup[off+key] == (i, key)
                    off += t*t
                    tested.add((dims, i))
                assert off == len(lookup) <= L
    # Three spare sizes, including one not divisible by any t=2,...,5.
    for h in (11, 12, 17):
        w = (h*h-1).bit_length()
        for key, label in product(range(h*h), range(33)):
            low = (key << w) | label
            assert divmod(low, 1 << w) == (key, label)
        for t in range(1, 6):
            width = h//t
            assert h-t < t*width <= h
            for i in range(t):
                assert divmod(i*width, width) == (i, 0)
        # Any cell can be the intersection. The upper right must write
        # exactly the same index and key as the upper left.
        dims = (2, 1, 3, 2)
        table = [(i, k) for i, t in enumerate(dims) for k in range(t*t)]
        for code, (i, k) in enumerate(table):
            for whole in range(h*h):
                cell = [[code, code], [(whole << w) | i]*2]
                for row, col in product(range(2), repeat=2):
                    if row:
                        assert divmod(cell[row][col], 1 << w) == (whole, i)
                    else:
                        assert table[cell[row][col]] == (i, k)
    print(f"Interval packing passed for {len(tested)} list/label pairs and all four flags.")


def grids():
    """Conditional deficits of graph states via the binary rank of the cut."""
    rng = Random(60829)
    trials = negative = 0
    for J, n in ((2, 1), (2, 3), (3, 2), (4, 1)):
        m = n*J*J
        ys = (1 << m)-1
        zs = ys << m
        rows, cols = [], []
        for path in product(range(J), repeat=n):
            rows.append(sum(1 << (i*J*J+J*j+k) for i, j in enumerate(path)
                            for k in range(J)))
            cols.append(sum(1 << (m+i*J*J+J*k+j) for i, j in enumerate(path)
                            for k in range(J)))
        assert all((s & (t >> m)).bit_count() == n for s in rows for t in cols)
        for group, mask in ((rows, ys), (cols, zs)):
            assert all(J*sum((v >> i) & 1 for v in group) == len(group)
                       for i in range(2*m) if (mask >> i) & 1)
        for _ in range(80):
            r = rng.randrange(1, m+2)
            size = 2*m+r+2
            ref = ((1 << r)-1) << (2*m)
            all_bits = (1 << size)-1
            graph = [0]*size
            den = rng.randrange(2, size+1)
            for i, j in combinations(range(size), 2):
                if not rng.randrange(den):
                    graph[i] |= 1 << j
                    graph[j] |= 1 << i

            def ent(a):
                return rank([graph[i] & (all_bits ^ a)
                             for i in range(size) if (a >> i) & 1])

            entropy_r = ent(ref)

            def deficit(a):
                return a.bit_count()+entropy_r-ent(ref | a)

            pairs = [s | t for s, t in product(rows, cols)]
            observed = F(sum(deficit(a) for a in pairs), len(pairs))
            negative += any(deficit(a) > a.bit_count() for a in pairs)
            bound = F(deficit(ys | zs)+(J-1)*(deficit(ys)+deficit(zs)), J*J)
            assert observed <= bound
            unconditioned = (2*m-ent(ys | zs)+(J-1)*(2*m-ent(ys)-ent(zs)))
            assert bound <= F(unconditioned + 2*r*(2*J-1), J*J)
            trials += 1
    assert negative
    # Two Bell pairs between corresponding diagonal entries of the two
    # arrays have full joint deficit 4 and separate deficits zero.
    # For J=2, correlated choices give expected deficit 2, exceeding 1.
    def matches(row, col):
        chosen_y = {(row, k) for k in range(2)}
        chosen_z = {(k, col) for k in range(2)}
        return 2*len(chosen_y & chosen_z & {(0, 0), (1, 1)})

    balanced = F(sum(matches(i, j) for i, j in product(range(2), repeat=2)), 4)
    correlated = F(sum(matches(i, i) for i in range(2)), 2)
    assert balanced == 1 < correlated == 2
    print(f"Two-sided sampling passed on {trials} graph states, {negative} with negative conditional entropy.")


def prime_readout():
    """The prefix is in F_(p²), the check is its constant coefficient."""
    words = 0
    for p in (3, 5, 7, 11):
        squares = {i*i % p for i in range(p)}
        a = next(i for i in range(1, p) if i not in squares)
        field = list(product(range(p), repeat=2))
        # h*u in Fp[x]/(x²-a), projected to the constant term.
        def check(h, u):
            return (h[0]*u[0]+a*h[1]*u[1]) % p

        for u in field:
            displacements = Counter(check(h, u) for h in field)
            if u != (0, 0):
                assert displacements == {i: p for i in range(p)}
            for h, w in product(field, range(p)):
                pre = tuple(-x % p for x in u)
                suffix = (w-check(h, u)) % p
                assert (suffix-check(h, pre)) % p == w
                words += 1
        # Fourier multiplier for the functional with coefficients f and g
        # is the indicator of its vanishing on the error graph.
        for g in range(p):
            hit = Counter(((-g*h[0]) % p, (-g*a*h[1]) % p) for h in field)
            assert (hit == {f: 1 for f in field}) if g else (hit == {(0, 0): p*p})
    print(f"Odd-prime Bell signs and flag multipliers passed on {words} readouts.")


def letter_switch():
    """Small rectangles, including zero uses on each side."""
    for L in (2, 3, 5):
        for a, c in product(range(4), repeat=2):
            n = min(a, c)
            words = list(product(range(L), repeat=n))
            for flags in product(range(2), repeat=a+c):
                out = set()
                for w in words:
                    read = tuple(("left" if flags[i] else
                                  "right" if flags[a+i] else "bell", x)
                                 for i, x in enumerate(w))
                    out.add(read)
                assert len(out) == min(L**a, L**c)
    print("The rectangular letter-switch decoder passed for all small patterns.")


if __name__ == "__main__":
    weyl()
    intervals()
    grids()
    prime_readout()
    letter_switch()
