"""Exact finite examples for the three-region construction."""

from fractions import Fraction as Q
from itertools import product
from random import Random

INDEX = range(3)
BITS = range(2)
UNIT = tuple(tuple(Q(i == j) for j in INDEX) for i in INDEX)


def transpose(a):
    return tuple(zip(*a))


def multiply(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in transpose(b))
                 for row in a)


def rotate(i, j, z):
    c, s = (1-z*z)/(1+z*z), 2*z/(1+z*z)
    rows = [list(row) for row in UNIT]
    rows[i][i] = rows[j][j] = c
    rows[i][j], rows[j][i] = s, -s
    out = tuple(tuple(row) for row in rows)
    assert multiply(out, transpose(out)) == UNIT
    return out


def label(basis):
    return multiply(transpose(basis[:2]), basis[:2])


def table(state, left, right):
    return {(x, y): multiply(multiply(left[x], state), transpose(right[y]))
            for x, y in product(BITS, repeat=2)}


def matched_check():
    count = 0
    cases = (Q(0), Q(1, 10**5), Q(1, 11), Q(-1, 2), Q(1))
    for coeffs in ((2, 3, 6), (0, 0, 7), (0, 7, 0), (6, 3, -2)):
        state = tuple(tuple(Q(coeffs[i], 7) * UNIT[i][j] for j in INDEX)
                      for i in INDEX)
        for x0, y0, x1, y1 in product(cases, repeat=4):
            left = (rotate(1, 2, x0), multiply(rotate(0, 1, x0), rotate(0, 2, x1)))
            right = (rotate(1, 2, y0), multiply(rotate(0, 1, y0), rotate(0, 2, y1)))
            post = multiply(multiply(label(left[0]), state), label(right[0]))
            alpha = sum(z*z for row in post for z in row)
            full, short = table(state, left, right), table(post, left, right)
            w, mismatch, disagree = Q(0), Q(0), Q(0)
            for (x, y), mat in full.items():
                assert sum(z*z for row in mat for z in row) == 1
                for i, j in product(INDEX, repeat=2):
                    p = mat[i][j]**2
                    if i < 2 and j < 2:
                        w += p/4
                        if x == y and i != j:
                            disagree += p
                    elif (i < 2) != (j < 2):
                        mismatch += p
            assert abs(w - alpha) <= 4 * mismatch
            for key in full:
                for i, j in product(BITS, repeat=2):
                    # Complete the third answer to zero on the compressed state.
                    mass = sum(short[key][a][b]**2 for a, b in product(INDEX, repeat=2)
                               if (a % 2, b % 2) == (i, j))
                    cond = mass / alpha if alpha else Q(i == j == 0)
                    err = abs(full[key][i][j]**2 - w * cond)
                    assert max(0, err - 32*mismatch)**2 <= 32**2*mismatch*disagree
            count += 1
    return count

def budget_check():
    r, q, a = Q(3, 16), 7, 13
    eps = Q(1, 2**18)
    penalty = int((2+Q(a*a, 2))/r) + 1
    assert eps*(a+1) <= r/(4*q*q)
    assert penalty*r/2 >= 1+Q(a*a, 4)
    count = 0
    for i, j, k in product(range(15), repeat=3):
        m, w = Q(i, 14), Q(i*j, 14*14)
        delta, d = 2*q*q*(m-w), Q(k, 14)*q*q*w
        surplus = r*(m-w) - eps*a*delta + eps*penalty*r*d/2
        keep = r*delta/(4*q*q) + eps*d
        # Square the remaining budget against the square-root cross term.
        assert surplus >= keep
        assert (surplus - keep)**2 >= (eps*a)**2*delta*d
        count += 1
    return count


def lottery_check():
    rng = Random(841655)
    count = 0
    for n, counts in ((48, (12, 20, 16)), (60, (24, 12, 24)), (84, (28, 28, 28))):
        for zero in range(3):
            pairs = [i for i, total in enumerate(counts)
                     for _ in range(total//2 - int(zero == i))]
            rng.shuffle(pairs)
            colours = [zero, *pairs, zero, *reversed(pairs)]
            assert all(colours.count(i) == counts[i] for i in range(3))
            assert all(colours[j] == colours[-j] for j in range(n))
            for col, total in enumerate(counts):
                # Row sums of the absolute Gram matrix bound the squared norm.
                row = [n*int(t == col) - total for t in colours]
                assert sum(row) == 0
                gram = sum(abs(sum(row[s] * row[(s+t) % n] for s in range(n)))
                           for t in range(n))
                for _ in range(5):
                    u, v = [[rng.randrange(-4, 5) for _ in range(n)] for _ in range(2)]
                    sums = [sum(u), sum(v)]
                    raw = sum(row[(t-s) % n]*u[s]*v[t] for t in range(n) for s in range(n))
                    var = [(sum(x*x for x in vec) - Q(z*z, n))
                           for vec, z in zip((u, v), sums)]
                    assert raw*raw <= gram*var[0]*var[1]
                    count += 1
    return count


if __name__ == "__main__":
    print(f"Checked {matched_check()} pairs of rational projective measurements, "
          f"{budget_check()} branch budgets and {lottery_check()} cyclic covariance bounds.")
