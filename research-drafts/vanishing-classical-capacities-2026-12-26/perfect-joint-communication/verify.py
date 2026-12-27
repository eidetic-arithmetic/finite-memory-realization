"""Exact finite checks for Perfect-Communication.tex, Python 3.10+ stdlib."""
from collections import Counter
from itertools import combinations, product
from math import comb
from operator import xor
from functools import reduce

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def bracket(a, b):
    """Parity of the symplectic pairing, with interleaved X and Z."""
    return ((((a & 0x5555) << 1) ^ ((a & 0xAAAA) >> 1)) & b).bit_count() % 2


def image(columns, x):
    return reduce(xor, (v for i, v in enumerate(columns) if (x >> i) & 1), 0)


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def lines():
    # b=1, q=2, M=4, r=0. Four controls, four targets.
    # Column x uses X for slope zero and Y for slope one.
    return [1 << i for i in range(8)] + [
        (1 << (8 + 2 * (2 * a + h) + x))
        ^ ((1 + 2 * a) << (2 * (2 * x + ((a & x) ^ h))))
        for a, h, x in product(range(2), repeat=3)
    ]


def physical_readout():
    cols = lines()
    assert rank(cols) == 16
    # Construct the whole dual chart by evaluating physical commutators.
    inverse = {}
    for physical in range(1 << 16):
        dual = sum(bracket(g, physical) << i for i, g in enumerate(cols))
        inverse[dual] = physical
    assert len(inverse) == 1 << 16
    dual_cols = [inverse[1 << i] for i in range(16)]
    assert all(image(dual_cols, d) == p for d, p in inverse.items())
    labels = [image(cols, v) for v in range(1 << 16)]
    for j in range(4):
        base = 8 + 2 * j
        mask = 3 << base
        axes = [v for i, v in enumerate(dual_cols) if not (1 << i) & mask]
        # All primal operators surviving the physical twirl.
        fixed = {v for v, p in enumerate(labels) if all(not bracket(z, p) for z in axes)}
        assert fixed == {i << base for i in range(4)}
        # Project the first-error subgroup onto the retained block.
        z_projection = Counter((v & mask) >> base for v in inverse if v & mask == 0)
        assert z_projection == Counter({0: 1 << 14})
        for h in range(16):
            seen = {}
            for w in range(2):
                a = sum(w << (9 + 2*i) for i in range(4))
                for u in range(16):
                    y = sum(((u >> i) & 1) * (1 + 2*((h >> i) & 1)) << (8 + 2*i)
                            for i in range(4))
                    # Every hidden control label is absorbed by the first noise.
                    p = inverse[a] ^ inverse[y]
                    block = bracket(cols[base], p) | (bracket(cols[base+1], p) << 1)
                    assert w == ((block >> 1) ^ ((block & 1) & (h >> j)))
                    assert seen.setdefault(block, w) == w
            assert len(seen) == 4
    print("Every physical label and all four line twirls passed. Every flag decodes.")


def radicals():
    cols = lines()
    weights = {}
    for r in range(5):
        for T in combinations(range(4), r):
            g = [cols[8+2*j+i] for j in T for i in (0, 1)]
            a = len(g) - rank([sum(bracket(x, y) << i for i, y in enumerate(g)) for x in g])
            assert a % 2 == 0 and a <= comb(r, 2)
            weights[frozenset(T)] = a
            for j in T:
                assert a <= weights[frozenset(T) - {j}] + r - 1
    print("Restricted nullities passed for all 16 supports.")


def sampling():
    # Signed conditional increments of a pure Bell pair plus a fixed system.
    # Two groups, orders interlaced. Test all pair placements on six positions.
    for a, b in combinations(range(6), 2):
        def entropy(s):
            return int((a in s) != (b in s))
        for ref in (set(), {a}, {b}):
            def conditional(s):
                return entropy((s-ref) | ref) - entropy(ref)
            grid = set(range(6))
            draws = [{i, j} for i in range(0, 6, 2) for j in range(1, 6, 2)]
            assert sum(conditional(s) for s in draws) >= 3 * conditional(grid)
    print("Signed sampling passed with all Bell-pair placements and reference choices.")


def scale():
    # Choose delta=1/2, b=2^t. Check both resource substitutions with
    # integer arithmetic. The inequality h2(1/(2q)) <= log2(8q)/(2q)
    # supplies an elementary upper bound without evaluating logarithms.
    for t in (10, 12, 14, 16):
        b = 1 << t
        d, r = b//8, 3*b//4
        for all_ports in (False, True):
            L = 1 << (b//8 if all_ports else b//2)
            s = L if all_ports else 1
            z = (s*b).bit_length()-1
            k = s*b*z
            q = 1 << ((s*b*z*z-1).bit_length())
            assert (3*L*k*q*q << t) < (1 << r)
            assert s * (b*(q.bit_length()+2)*k+6*d*q)*z <= 4*k*q
    print("Both exponential port parameter choices passed.")


if __name__ == "__main__":
    physical_readout()
    radicals()
    sampling()
    scale()
