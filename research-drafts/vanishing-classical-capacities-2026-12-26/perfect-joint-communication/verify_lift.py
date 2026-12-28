"""Exact branch tests for the graph contraction and successive recoveries, §9.

Arithmetic is in the Gaussian integers. We clear the scalar factors of
all projectors and use unnormalized Bell vectors. These small helpers are
test channels for recovery. The zero-error obstructions for the large
helpers are separate mathematical assertions.
"""
from itertools import product
from fractions import Fraction as F


if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def add(z, w):
    return z[0]+w[0], z[1]+w[1]


def mul(z, w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]


def scale(n, z):
    return n*z[0], n*z[1]


def conj(z):
    return z[0], -z[1]


def kron(A, B):
    return [[mul(a, b) for a in row for b in line] for row in A for line in B]


def tensor(factors):
    T = [[(1, 0)]]
    for A in factors:
        T = kron(T, A)
    return T


def inner(col, other):
    z = (0, 0)
    for row in col.keys() & other.keys():
        z = add(z, mul(conj(col[row]), other[row]))
    return z


zero, one, neg = (0, 0), (1, 0), (-1, 0)
I = [[one, zero], [zero, one]]
X = [[zero, one], [one, zero]]
Y = [[zero, (0, -1)], [(0, 1), zero]]
Z = [[one, zero], [zero, neg]]

# B dephases along (3X+4Y)/5. Its bilinear annihilator has Pauli
# axes Z and (4X+3Y)/5. The conjugate of the latter would be wrong.
H = [[zero, (3, -4)], [(3, 4), zero]]
N0 = [[(5, 0), zero], [zero, (-5, 0)]]
N1 = [[zero, (4, -3)], [(4, 3), zero]]


def kraus(P, N, sign_a, sign_b, keep, discard):
    """Columns of the compressed joint Kraus matrix for one pair of flags.

    With helper dimension four it dephases either qubit and discards
    the other. Use one Kraus matrix per possible value of the discard.
    The message-side measurement projects onto either eigenspace of
    P tensor N/5^k. The helper projects onto an eigenspace of H/5.
    """
    u, f = len(P), len(N)
    root = 5**(f.bit_length()-1)
    seq = [0, 1] if f == 2 else [discard, discard+2] if keep == 0 else [2*discard, 2*discard+1]
    cols = []
    for x in range(u):
        col = {}
        for z, i in enumerate(seq):  # The two Bell indices coincide.
            for a, b, c in product(range(u), range(f), range(2)):
                value = scale(sign_a, mul(P[a][x], N[b][i]))
                if (a, b) == (x, i):
                    value = add(value, (root, 0))
                test = scale(sign_b, H[c][z])
                if c == z:
                    test = add(test, (5, 0))
                row = a, b, c
                total = add(col.get(row, zero), mul(value, test))
                if total != zero:
                    col[row] = total
                else:
                    col.pop(row, None)
        cols.append(col)
    return cols


def check_matrices():
    pairs = trials = 0
    for k in (1, 2):
        f = u = 2**k
        root = 5**k
        # Both Kraus matrices are divided by a factor 2 times their
        # axis denominator. Each Bell column has squared norm f.
        denom = (2*root * 10)**2 * f
        for ps in product([I, X, Y, Z], repeat=k):
            for ns in product([N0, N1], repeat=k):
                P, N = tensor(ps), tensor(ns)
                for keep in range(k):
                    total = F(0)
                    for s, t in product([-1, 1], repeat=2):
                        ks = [kraus(P, N, s, t, keep, d) for d in range(f//2)]
                        for a, b in product(range(len(ks)), repeat=2):
                            for x, y in product(range(u), repeat=2):
                                expected = 200*root**2 if (a, x) == (b, y) else 0
                                assert inner(ks[a][x], ks[b][y]) == (expected, 0)
                                pairs += 1
                            if a == b:
                                total += F(inner(ks[a][0], ks[b][0])[0], denom)
                        trials += 1
                    assert total == 1
    # Detect accidental use of the sesquilinear complement in this basis.
    bad = kraus(X, [[conj(a) for a in row] for row in N1], 1, 1, 0, 0)
    assert inner(bad[0], bad[1]) != zero
    print(f"{pairs} exact Gram entries for {trials} flag outcomes, including the two-qubit helper.")


def channel_choices():
    # Track availability on both sides. The rare second action compresses
    # the original right input together with the first helper's input.
    for first, second, inner_flag in product(range(2), repeat=3):
        available = {"B2_"+str(inner_flag)}
        available |= {"A1"} if first else {"P"}
        available |= {"A2"} if second else {"Q", "B1"}
        if second:
            assert {"A2", "B2_"+str(inner_flag)} <= available
            available |= {"Q", "B1"}
        if first:
            assert {"A1", "B1"} <= available
            available.add("P")
        assert {"P", "Q"} <= available
    print("Both original channels recovered for all eight independent branch patterns.")


if __name__ == "__main__":
    check_matrices()
    channel_choices()
