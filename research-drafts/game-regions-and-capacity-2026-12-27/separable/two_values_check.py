"""Finite exact checks for two-values.tex. Run with Python 3."""

from fractions import Fraction as F
from itertools import product


def check_digits():
    b = 8
    times = [2, 4, 5, 11, 12, 18, 25]
    weights = [F(b - 1, b ** (v + 1)) for v in times]

    def read(x):
        result = []
        for w in weights:
            d = int(2 * x > w)
            x -= d * w
            assert 0 <= x <= w / (b - 1)
            result.append(d)
        return result

    for bits in product((0, 1), repeat=6):
        left = [0]
        right = [1]
        for a, bbit in zip(bits[::2], bits[1::2]):
            left.extend([a, 0])
            right.extend([1, 1 - bbit])
        gap = [v - u for u, v in zip(left, right)]
        values = []
        for column in (left, right, gap):
            x = sum(w * d for w, d in zip(weights, column))
            assert read(x) == column
            assert read(x + weights[-1] / (b - 1)) == column
            values.append(x)
        assert values[1] - values[0] == values[2] >= weights[0]
        assert tuple(1 - d for d in gap[1:]) == bits


def scale(c, m):
    return tuple(tuple(c * x for x in row) for row in m)


def add(*ms):
    return tuple(tuple(map(sum, zip(*rows))) for rows in zip(*ms))


def transpose(m):
    return tuple(zip(*m))


def mul(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col))
                       for col in transpose(b)) for row in a)


def norm2(a):
    return sum(x * x for row in a for x in row) / F(len(a))


def diff(a, b):
    return add(a, scale(-1, b))


def comm(a, b):
    return diff(mul(a, b), mul(b, a))


I = ((1, 0), (0, 1))
S = ((F(7, 5), 0), (0, F(1, 5)))
R = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
Z = ((1, 0), (0, -1))


def free_word(word):
    # The two base generators are a rotation and a reflection.
    d = {1: R, 2: Z, -1: transpose(R), -2: transpose(Z)}
    u = I
    for i in word:
        u = mul(u, d[i])
    return u


def conjugate(i):
    return (1,) * i + (2,) + (-1,) * i


def test_spectral(p, q):
    disagreement = norm2(diff(mul(p, S), mul(S, q)))
    assert max(norm2(comm(S, p)), norm2(comm(S, q))) <= 2 * disagreement
    vals = [S[i][i] for i in range(2)]
    exact = F(0)
    for lo, hi in zip([0] + sorted(x * x for x in vals),
                      sorted(x * x for x in vals)):
        cut = tuple(tuple(int(i == j and vals[i] ** 2 >= hi)
                          for j in range(2)) for i in range(2))
        exact += (hi - lo) * norm2(comm(cut, p))
    joint = sum(abs(vals[i] ** 2 - vals[j] ** 2) * p[i][j] ** 2
                for i, j in product(range(2), repeat=2)) / 2
    assert exact == joint
    assert exact ** 2 <= 4 * norm2(S) * norm2(comm(S, p))


def pair_expectation(a, b):
    # vec(S) and right action by transpose, with normalized trace.
    t = mul(mul(mul(S, a), S), transpose(b))
    return sum(t[i][i] for i in range(2)) / F(2)


def group_check():
    assert norm2(S) == 1
    n = 3
    labels = range(1, n + 1)
    u = {i: free_word(conjugate(i)) for i in labels}
    assert norm2(comm(u[1], u[2])) > 0
    yes = {i: scale(F(1, 2), add(I, x)) for i, x in u.items()}
    for p, q in product(yes.values(), repeat=2):
        assert mul(p, p) == p == transpose(p)
        test_spectral(p, q)

    # Expand effects into actual rational free-group coefficients.
    def expansion(i, sign):
        w = conjugate(i)
        return [((), F(1, 2)), (w, F(sign, 4)),
                (tuple(-j for j in reversed(w)), F(sign, 4))]

    ring = {}
    table = F(0)
    for i, j in product(labels, repeat=2):
        for a, b in product((1, -1), repeat=2):
            win = (a == b) if i == j else (a != b if i + j == 4 else a + b >= 0)
            if not win:
                continue
            p = yes[i] if a == 1 else diff(I, yes[i])
            q = yes[j] if b == 1 else diff(I, yes[j])
            table += pair_expectation(p, q) / n ** 2
            for (w, c), (v, d) in product(expansion(i, a), expansion(j, b)):
                ring[w, v] = ring.get((w, v), 0) + c * d / n ** 2
    x = sum(c * pair_expectation(free_word(w), free_word(v))
            for (w, v), c in ring.items())
    assert 0 < x == table < 1
    return x


if __name__ == "__main__":
    check_digits()
    print("64 digit pairs, gap recovery, spectral estimates, group score", group_check())
