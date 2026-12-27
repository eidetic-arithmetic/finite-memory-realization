"""Tensor bound, prefix shortening and the sharp dummy threshold in clean.tex."""

from fractions import Fraction as F
from itertools import product


def prefix_bounds():
    count = 0
    for flat in product(range(3), repeat=4):
        v = [flat[:2], flat[2:]]
        for base, p, d in [(2, 1, 2), (2, 1, 1), (6, 1, 1), (2, 2, 1), (2, 3, 2)]:
            # m=base**p makes the upper bound at weight s=p/d rational after powering by d.
            m = base**p
            c_power = 0
            for h in product(range(3), repeat=2):
                g = [min(2, v[0][i] + h[0], v[1][i] + h[1]) for i in range(2)]
                c_power = max(
                    c_power,
                    sum(F(1, base ** (d * u)) for u in h) ** p * sum(m**u for u in g) ** d,
                )
            for n in (1, 2, 3):
                words = list(product(range(2), repeat=n))
                visible = [
                    [m ** sum(v[x][i] for x, i in zip(row, selector)) for row in words]
                    for selector in words
                ]
                power = c_power**n
                for mask in range(1, 1 << len(words)):
                    lhs = (
                        mask.bit_count() ** p
                        * sum(
                            min(length for j, length in enumerate(col) if (1 << j) & mask)
                            for col in visible
                        )
                        ** d
                    )
                    assert lhs <= power
                    count += 1
    print("rational weighted prefix bounds", count)


def shortening():
    """Use even-parity words, shorten, transmit, and compare actual observations."""
    count = 0
    for m in (2, 3, 6):
        # One erased coordinate per word comes from the only row with h_x=1.
        n, D = 3, 2
        h = (0, 1)
        g = (1, 2)
        v = ((1, 2), (0, 1))
        code = [u for u in product(range(m), repeat=n * D) if sum(u) % m == 0]
        first = [row for row in product(range(2), repeat=n) if sum(row) == 1]
        for i in product(range(2), repeat=n):
            J = {t * D + j for t in range(n) for j in range(g[i[t]])}
            second = [u for u in code if all(k in J or z == 0 for k, z in enumerate(u))]
            assert len(second) == m ** (len(J) - 1)
            decoded = {}
            for u in second:
                z = [
                    tuple(u[t * D + j] for j in reversed(range(g[it]))) + (0,) * (D - g[it])
                    for t, it in enumerate(i)
                ]
                for a in first:
                    visible = tuple(z[t][: v[x][i[t]]] for t, x in enumerate(a))
                    assert all(len(visible[t]) >= g[i[t]] - h[x] for t, x in enumerate(a))
                    assert decoded.setdefault(visible, u) == u
                    count += 1
    print("prefix observations after shortening", count)


def thresholds():
    count = 0
    for r, q in product(range(2, 13), repeat=2):
        for L in range(2 * r * (q - 1) + 1):
            c = (q - 1 + F(1, r)) * (L + r)
            assert (c > q * (L + 1)) == (L < r * (q - 1))
            count += 1
    for k in range(1, 81):
        assert max(F(2**k + 2 ** (k - j), 2) * (k + j) for j in range(k + 1)) == k * (2**k + 1)
    print("dummy thresholds", count, "binary optima", 80)


if __name__ == "__main__":
    prefix_bounds()
    shortening()
    thresholds()
