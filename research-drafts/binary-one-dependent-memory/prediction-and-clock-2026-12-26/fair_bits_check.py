"""Exact support, slice, and marker checks for the independent control phase."""

from collections import defaultdict
from fractions import Fraction as F
import sympy as sp

def complex_product(left, right):
    a, b = left
    c, d = right
    return a * c - b * d, a * d + b * c


def conjugate(point):
    return point[0], -point[1]


def circle(n):
    return F(n * n - 1, n * n + 1), F(2 * n, n * n + 1)


def solve(linear, targets):
    matrix = [list(map(F, row)) + [F(value)] for row, value in zip(linear, targets, strict=True)]
    for j in range(len(matrix)):
        pivot = next(i for i in range(j, len(matrix)) if matrix[i][j])
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        divisor = matrix[j][j]
        matrix[j] = [value / divisor for value in matrix[j]]
        for i, row in enumerate(matrix):
            if i != j and row[j]:
                coefficient = row[j]
                matrix[i] = [x - coefficient * y for x, y in zip(row, matrix[j], strict=True)]
    return tuple(row[-1] for row in matrix)


def basis(point, derivative=False):
    c, s = point
    c2, s2 = complex_product(point, point)
    return (0, -s, c, -2 * s2, 2 * c2) if derivative else (1, c, s, c2, s2)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


class Machine:
    def __init__(self, r, weights):
        self.r, self.weights = r, weights
        self.c = 1 + weights[0]

    def h(self, vector, shift=0):
        return sum(weight * self.weights[j + shift] for j, weight in vector.items())

    def apply_a(self, state, times=1):
        x, vector = state
        multiplier = self.r**times
        return x, {j + times: multiplier * weight for j, weight in vector.items()}

    def apply_b(self, state):
        x, vector = state
        h = self.h(vector)
        return h, {0: x + h, **{j + 1: -self.r * weight for j, weight in vector.items()}}

    def mass(self, state):
        x, vector = state
        return x + self.h(vector)

    def conditional(self, state, successor):
        return self.mass(successor) / (self.c * self.mass(state))


def form_terms(kind):
    if kind == "motzkin":
        return 3, (
            ((2, 1, 0), 1), ((1, 2, 0), 1), ((0, 0, 3), 1), ((1, 1, 1), -3),
        )
    assert kind == "horn"
    terms = []
    for first in (0, 5):
        for i in range(first, first + 5):
            for j in range(i, first + 5):
                coefficient = 1 if i == j else (-2 if (j - i) in (1, 4) else 2)
                powers = tuple((k == i) + (k == j) for k in range(10))
                terms.append((powers, coefficient))
    return 10, terms


def power(value, exponent):
    result = 1
    for _ in range(exponent):
        result *= value
    return result


def form_value(kind, values):
    dimension, terms = form_terms(kind)
    assert len(values) == dimension
    result = 0
    for powers, coefficient in terms:
        for item, exponent in zip(values, powers, strict=True):
            coefficient *= power(item, exponent)
        result += coefficient
    return result


def laurent(kind):
    """Expand the full Laurent polynomial, retaining exact cancellations."""
    dimension, terms = form_terms(kind)
    coefficients = defaultdict(int)
    for powers, coefficient in terms:
        expansion = {(0,) * dimension: coefficient}
        for coordinate, exponent in enumerate(powers):
            for _ in range(exponent):
                successor = defaultdict(int)
                for frequency, old in expansion.items():
                    for shift, scale in ((-1, -1), (0, 2), (1, -1)):
                        shifted = (*frequency[:coordinate], frequency[coordinate] + shift,
                                   *frequency[coordinate + 1:])
                        successor[shifted] += scale * old
                expansion = successor
        for frequency, value in expansion.items():
            coefficients[frequency] += value
    return {frequency: value for frequency, value in coefficients.items() if value}


def horn_and_scalar():
    rows = []
    for index in range(5):
        for triple in ((1, 1, 0), (1, -1, 0), (1, sp.sqrt(2), 1)):
            vector = [0] * 10
            for offset, value in enumerate(triple):
                vector[(index + offset) % 5] = value
            assert sp.expand(form_value("horn", tuple(value**2 for value in vector))) == 0
            rows.append([vector[i] * vector[j] for i in range(5) for j in range(i, 5)])
    assert sp.Matrix(rows).rank() == 15
    c = sp.symbols("c")
    square = 4 * (1-c*c) * (1+c)**2 / 27
    witness = (2*c-1)**2 * (4*c*c+12*c+11) / 108
    assert sp.expand(sp.Rational(1, 4) - square - witness) == 0
    # 4c^2+12c+11-3 = 4(c+1)(c+2) >= 0 for c in [-1,1].
    assert sp.expand(4*c*c + 12*c + 8 - 4*(c+1)*(c+2)) == 0
    assert 2 * F(5, 8) - 1 == F(1, 4)
    slope = sp.symbols("s")
    # A rational circle displacement has D_i = 4 xi_i^2 s^2/(1+xi_i^2 s^2).
    for name, order, dimension in (("motzkin", 6, 3), ("horn", 4, 10)):
        leading = [sp.expand(4 * i * i * slope**2) for i in range(1, dimension + 1)]
        target = 4**(order//2) * form_value(name, tuple(i*i for i in range(1, dimension+1)))
        assert sp.expand(form_value(name, leading)) == target * slope**order
        assert target > 0
    print("Horn zeros span all 15 quadratic tests; scalar range square and sliced germ orders verified")


def orbit(angles, largest):
    result = [tuple((F(1), F(0)) for _ in angles)]
    for _ in range(largest):
        result.append(tuple(complex_product(point, step) for point, step in zip(result[-1], angles, strict=True)))
    return result


def displacement(point, center):
    return 2 - 2 * complex_product(point, conjugate(center))[0]


def certify_factor(coeff, center, margin):
    """Check f=(1-cos(t-center))*g with g>margin on the circle."""
    constant, cosine, sine, cosine2, sine2 = coeff
    c, s = center
    c2, s2 = complex_product(center, center)
    relative = (constant, cosine*c + sine*s, sine*c - cosine*s,
                cosine2*c2 + sine2*s2, sine2*c2 - cosine2*s2)
    g_cos = -2 * relative[3]
    g_sin = -2 * relative[4]
    g_const = relative[0] + g_cos / 2
    assert relative == (g_const-g_cos/2, g_cos-g_const, g_sin, -g_cos/2, -g_sin/2)
    assert g_const > margin
    assert (g_const-margin)**2 > g_cos*g_cos + g_sin*g_sin


def slice_checks(kind, expected_spatial, expected_total):
    polynomial = laurent(kind)
    assert len(polynomial) == expected_spatial
    dimension, _ = form_terms(kind)
    eps, r, m = F(1, 10**6), F(7, 8), 10
    orbit_points = orbit(tuple(circle(n) for n in (10, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)[:dimension+1]),
                         2*m+2+4+7)  # two ones, four phase shifts, seven amplification steps
    a, b = orbit_points[m], orbit_points[2*m+1]
    coeff = solve(
        (basis(a[0]), basis(a[0], True), basis(b[0]), basis(b[0], True), basis(orbit_points[0][0])),
        (0, 0, 1, 0, F(5, 8)),
    )
    assert dot(coeff, basis(a[0])) == dot(coeff, basis(a[0], True)) == 0
    assert dot(coeff, basis(b[0])) == 1 and dot(coeff, basis(b[0], True)) == 0
    deficit = (1 - coeff[0], *(-value for value in coeff[1:]))
    certify_factor(coeff, a[0], F(0))
    certify_factor(deficit, b[0], eps * (800 if kind == "horn" else 192))
    assert len(polynomial) * 3 + 2 == expected_total
    # Only the first-axis ±1 and constant coefficients can overlap p.
    fixed = polynomial[(0,) * dimension]
    assert coeff[0] + eps * fixed > 0
    assert coeff[3:5] != (0, 0)
    assert (coeff[1]-eps*fixed*b[0][0], coeff[2]-eps*fixed*b[0][1]) != (0, 0)

    def response(point):
        j_value = form_value(kind, tuple(displacement(x, center)
                                         for x, center in zip(point[1:], a[1:], strict=True)))
        assert j_value >= 0
        return dot(coeff, basis(point[0])) + eps * displacement(point[0], b[0]) * j_value / 2

    def q(point):
        value = response(point)
        assert 0 <= value <= 1
        return 1 + (1 + eps / r) * value

    weights = [r + eps * q(point) for point in orbit_points]
    assert weights[m] == r + eps and r * weights[2*m+1] == weights[m]**2
    machine = Machine(r, weights)
    checked = 0

    def visit(state, depth):
        nonlocal checked
        assert machine.mass(state) > 0
        checked += 1
        if depth:
            zero, one = machine.apply_a(state), machine.apply_b(state)
            conditional = machine.conditional(state, zero)
            assert conditional + machine.conditional(state, one) == 1
            assert F(46, 100) < conditional < F(54, 100)
            visit(zero, depth - 1)
            visit(one, depth - 1)

    visit((F(1), {0: F(1)}), 6)

    # The limit experiment after a long preparation. Test the powers
    # of r and the conditional comparison even at exact contact.
    for i in range(5):
        middle = machine.apply_a(machine.apply_b((F(0), {m+i: F(1)})), m)
        tested = machine.apply_b(middle)
        x, vector = tested
        expected = r**m * (weights[m] * weights[m+i] - r * weights[2*m+i+1])
        assert x == expected and x >= 0
        assert (x == 0) == (i == 0)
        t = sum(vector.values())
        assert t > 0
        response_odds = x / (r*t)
        for lag in range(7):
            waiting = machine.apply_a(tested, lag)
            exact = machine.conditional(waiting, machine.apply_a(waiting))
            odds = response_odds / (r**lag)
            assert abs(exact - (r+odds) / ((1+r)*(1+odds))) < 10*eps

    for offsets in orbit_points[:5]:
        varying_x = offsets[1:]
        near_a = (a[0], *(complex_product(x, y) for x, y in zip(a[1:], varying_x, strict=True)))
        near_b = (b[0], *(complex_product(x, y) for x, y in zip(b[1:], varying_x, strict=True)))
        assert response(near_b) == 1
        coefficient = r**m * (r + eps) * eps**2 * (1 + eps / r) * displacement(a[0], b[0]) / 2
        first_mass = r**m * ((r + eps) * (r + eps * q(near_a)) - r * (r + eps * q(near_b)))
        expected = coefficient * form_value(kind, tuple(2 - 2*x[0] for x in varying_x))
        assert first_mass == expected and coefficient > 0
    print(f"{kind}: {expected_spatial} spatial and {expected_total} sliced frequencies; "
          f"one-dependent rank at most {expected_total+1}; marker rank at most {expected_spatial+3}; "
          f"global response range, {checked} word states, 35 lag tests, and 5 exact slice comparisons")


def span_rank(seed, matrices):
    basis_vectors = []
    stack = [seed]
    while stack:
        candidate = stack.pop()
        if sp.Matrix.hstack(*basis_vectors, candidate).rank() > len(basis_vectors):
            basis_vectors.append(candidate)
            stack.extend(matrix * candidate for matrix in matrices)
    return len(basis_vectors)


def marker(rate):
    """Reset, a four-phase cyclic clock, and a low/high amplification pair."""
    size = 7
    reset, low, high = 0, 5, 6
    test = tuple(map(sp.Rational, (F(1, 4), F(1, 8), F(1, 16), F(1, 8))))
    lam, half = 1 / (1 + rate), sp.Rational(1, 2)
    zero, one = sp.zeros(size), sp.zeros(size)
    zero[1, reset] = one[reset, reset] = half
    for phase, probability in enumerate(test):
        current, successor = 1 + phase, 1 + (phase + 1) % 4
        zero[successor, current] = half
        one[low, current] = (1 - probability) * half
        one[high, current] = probability * half
    zero[low, low], zero[high, high] = lam, lam * rate
    one[reset, low], one[reset, high] = 1-lam, 1-lam*rate
    mass = sp.ones(1, size)
    total = zero + one
    assert mass * total == mass
    assert one**2 == sp.eye(size)[:, reset] * (mass * one**2)
    assert all(value > 0 for value in mass * one**2)
    stationary, = (total - sp.eye(size)).nullspace()
    stationary /= (mass * stationary)[0]
    assert all(weight > 0 for weight in stationary) and total * stationary == stationary
    assert span_rank(stationary, (zero, one)) == size
    assert span_rank(mass.T, (zero.T, one.T)) == size
    checked = 0

    def visit(state, depth):
        nonlocal checked
        weight = (mass * state)[0]
        assert weight > 0
        checked += 1
        if depth:
            first, second = zero * state, one * state
            ratio = (mass * first)[0] / weight
            assert lam <= ratio <= lam * rate
            assert zero * (one**2 * state) == sp.eye(size)[:, 1] * (mass * one**2 * state)[0] * half
            visit(first, depth - 1)
            visit(second, depth - 1)

    visit(stationary, 7)
    for phase, h in enumerate(test):
        state = one * zero**phase * zero * sp.eye(size)[:, reset]
        for lag in range(6):
            waiting = zero**lag * state
            ratio = (mass * zero * waiting)[0] / (mass * waiting)[0]
            odds = rate**lag * h / (1 - h)
            assert ratio == lam * (1 + rate * odds) / (1 + odds)
    print(f"marker R={rate}: exact stationary rank {size}; 11 synchronizes; "
          f"{checked} word states and 24 lag comparisons")


def gap_balance():
    for rate in (F(3, 2), F(8, 7), F(100, 99)):
        lam = 1 / (1 + rate)
        bias = (rate - 1) / (2 * (1 + rate))
        gap = lam * rate * (rate - 1) / (1 + rate*rate)
        rho = lam * (1 + rate) / (1 + rate*rate)
        assert gap == bias * (1 - 4*bias*bias) / (1 + 4*bias*bias)
        assert rho == lam - gap and rho*rate*rate - lam*rate == gap and 2*rho > lam
        for odds in (F(0), F(1, 4), F(1), F(4), F(10)):
            response = (1 + rate*odds) / (1 + odds)
            assert abs(rho * response**2 - lam * response) <= gap
    print("Sharp E(b) endpoint balance and cubic deficit verified at three rational rates")


if __name__ == "__main__":
    horn_and_scalar()
    slice_checks("horn", 121, 365)
    slice_checks("motzkin", 43, 131)
    marker(sp.Rational(8, 7))
    gap_balance()
