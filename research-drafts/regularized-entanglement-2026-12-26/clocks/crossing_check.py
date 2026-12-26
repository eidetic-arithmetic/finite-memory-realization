"""Exact finite checks for crossing.tex. Pure Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

P = 7
F = range(P)
RNG = Random(771394)
DIRECTIONS = [(0, 1), (1, 0), (1, -1), (1, 1), (1, 0), (1, 4)]


def gate(x, y, adjoint=False):
    if not adjoint:
        return (x+y) % P, (x-y) % P, x**5 * y % P
    a, b = 4*(x+y) % P, 4*(x-y) % P
    return a, b, -(a**5 * b) % P


def derivative(adjoint, x, y, h):
    values = {(a, b): gate(a, b, adjoint)[2] for a, b in product(F, repeat=2)}
    for c, (u, v) in zip(h, DIRECTIONS):
        values = {(a, b): (values[(a+c*u) % P, (b+c*v) % P] - value) % P
                  for (a, b), value in values.items()}
    return values[x, y]


def phase_checks():
    for adjoint in [False, True]:
        support = []
        for x, y in product(F, repeat=2):
            a, b, phase = gate(x, y, adjoint)
            assert gate(a, b, not adjoint) == (x, y, -phase % P)
            support.append((x, y, a, b))
            for h in [[1]*6, [RNG.choice(F) for _ in DIRECTIONS],
                      [RNG.randrange(1, P) for _ in DIRECTIONS]]:
                assert derivative(adjoint, x, y, h) == prod(h) % P
        for i, j in combinations(range(4), 2):
            assert len({(v[i], v[j]) for v in support}) == P**2
    print("Both gates, twelve flattenings and 294 sixth differences verified.")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b)) % P


def rank(rows):
    pivots = {}
    for row in rows:
        for j, old in pivots.items():
            row = [(x-row[j]*y) % P for x, y in zip(row, old)]
        if any(row):
            j = next(i for i, x in enumerate(row) if x)
            inverse = pow(row[j], -1, P)
            pivots[j] = [x*inverse % P for x in row]
    return len(pivots)


def code_count(matrix):
    k = len(matrix)
    basis = [tuple(int(i == j) for j in range(k)) + tuple(row)
             for i, row in enumerate(matrix)]
    code = [tuple(dot(x, col) for col in zip(*basis))
            for x in product(F, repeat=k)]
    distribution = Counter({(1,)*len(basis[0]): 1})
    for _ in range(4):
        new = Counter()
        for a, mass in distribution.items():
            for b in code:
                new[tuple(x*y % P for x, y in zip(a, b))] += mass
        distribution = new
    assert distribution.total() == P**(4*k)
    count = 0
    for w, mass in distribution.items():
        u, v = w[:k], w[k:]
        H = [[(int(i == j)*u[i] + sum(a*b*c for a, b, c
                                      in zip(v, matrix[i], matrix[j]))) % P
              for j in range(k)] for i in range(k)]
        kernel = P**(k-rank(H))
        direct = sum(all(dot(y, g) == 0 for g in basis)
                     for y in (tuple(a*b % P for a, b in zip(w, c))
                               for c in code))
        assert kernel == direct
        count += mass*direct
    return Fraction(count, len(code)**5)


def minor(A, I, J):
    return [[A[i][j] for j in J] for i in I]


def maximal(A):
    size = len(A)
    for t in range(size//2, -1, -1):
        sets = list(combinations(range(size), t))
        for J in sets:
            good = [I for I in sets if rank(minor(A, I, J)) == t]
            for R, S in product(good, repeat=2):
                if set(R).isdisjoint(S):
                    return R, S, J
    raise AssertionError("empty tuple always admissible")


def residual(A, j, I, J):
    k = len(A)
    for coeff in product(F, repeat=len(J)):
        diff = [(A[i][j] - dot(coeff, [A[i][l] for l in J])) % P
                for i in range(k)]
        if all(diff[i] == 0 for i in I):
            return diff
    raise AssertionError("nonsingular interpolation")


def minor_checks():
    cases = 0
    for k in range(1, 8):
        for j in range(20):
            A = [[RNG.choice(F) if i == l or j > 3 else 0
                  for i in range(k)] for l in range(k)]
            if rank(A) < k:
                continue
            R, S, J = maximal(A)
            other = set(range(k)) - set(R) - set(S)
            B = [[0]*k for _ in range(k)]
            for c in set(range(k)) - set(J):
                col = min([residual(A, c, I, J) for I in [R, S]],
                          key=lambda v: sum(v[i] != 0 for i in other))
                assert sum(col[i] != 0 for i in other) <= 1
                for i in other:
                    B[i][c] = col[i]
            assert rank([[(x-y) % P for x, y in zip(a, b)]
                         for a, b in zip(A, B)]) <= 3*len(J)
            assert rank(B) >= k - 3*len(J)
            cases += 1
    for x in range(1, P):
        assert (1+x**6) % P != 0
    print("Maximal disjoint-minor residual checks:", cases)


def gram_check():
    # Random coordinate projections in the computational basis.
    # Each G is diagonal, and each contributing phase has modulus one.
    d = 2
    choices = list(combinations(F, d))
    mean, variance = [0]*P, 0
    for X, Y, Z in product(choices, repeat=3):
        gram = Counter((x-y) % P for x in X for y in Y if (x+y) % P in Z)
        for j in F:
            mean[j] += gram[j]
            variance += (P**2 * gram[j] - d**3)**2
    samples = len(choices)**3
    assert all(P**2*m == d**3*samples for m in mean)
    assert variance <= 9*P**6*samples
    print("Coordinate Gram trials:", samples, "variance:",
          Fraction(variance, P**4*samples))


if __name__ == "__main__":
    phase_checks()
    minor_checks()
    for M in [[[1]], [[1, 1]], [[1, 0], [2, 0]],
              [[1, 0], [0, 2]], [[3, 2], [5, 3]]]:
        print("Five-fold product probability:", M, code_count(M))
    gram_check()
