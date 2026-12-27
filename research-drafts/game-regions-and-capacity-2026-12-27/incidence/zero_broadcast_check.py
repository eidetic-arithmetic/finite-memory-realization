"""Finite exact tests for zero-broadcast.tex. Run with python3 -B."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def triangular():
    # At the imaginary specialization write each column in the
    # basis ((1,i), (0,1)). All numbers are Gaussian integers.
    columns = (((1, -1j), (0, 1)), ((1, 0), (-1j, 0)))
    count = 0
    for n in range(1, 6):
        words = tuple(product((0, 1), repeat=n))
        for key in words:
            for payload in words:
                for index in words:
                    entry = prod(columns[k][v][1 - j]
                                 for k, v, j in zip(key, payload, index))
                    if key == index:
                        assert entry != 0
                    if any(k and not j for k, j in zip(key, index)):
                        assert not entry
                    count += 1
    return count


def thresholds():
    count = 0
    for c, w in product((0, 1), repeat=2):
        real, dummy = 1 + c + 2*w, 8 - 2*w
        assert real + dummy == 9 + c
        assert (real >= 2, real >= 3, real >= 4, real >= 5) == (
            bool(c or w), bool(w), bool(c and w), False)
        assert dummy >= 5
    for source, target, t in product(range(1, 9), range(1, 9), range(1, 10)):
        selected = int(source >= t)
        exposed = int(target >= t)
        correction = ((2 * target - 2*t + 1) * exposed
                      - (2 * source - 2*t + 1) * selected)
        for entropy in range(11):
            # Keep the raw sum term, then summing over slots uses
            # equality of the two total weights.
            charge = Q(source * entropy, 10)
            term = Q(2*t - 1, 2)
            threshold = (term * Q(entropy, 10)
                         + Q(selected * entropy, 20)
                         + (1 - selected) * (source - term))
            assert charge >= threshold
            residual = (threshold - (1-exposed) * target
                        - term * (Q(entropy, 10) - (1-exposed)))
            assert residual == source - target + Q(correction, 2) + Q(selected * entropy, 20)
            count += 1
    return count


def cyclic():
    count = 0
    for length in range(1, 9):
        for mask in range(1 << 10):
            bits = [(mask >> j) & 1 for j in range(10)]
            raw = sum(sum(bits[(i+j) % 10] for j in range(length)) for i in range(10))
            assert raw == length * sum(bits)
            count += 1
    return count


if __name__ == "__main__":
    print("triangular coefficients", triangular())
    print("threshold vertices", thresholds())
    print("cyclic charges", cyclic())
