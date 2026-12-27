"""Check binomial and ramp identities in signed-payoffs.tex over the rationals."""

from fractions import Fraction as Q
from itertools import pairwise, product
from math import comb


PARAMETERS = (Q(0), Q(1, 7), Q(1, 3), Q(1, 2), Q(3, 4), Q(1))


def binomial_weights(n, p):
    return [comb(n, k) * p**k * (1 - p) ** (n - k) for k in range(n + 1)]


def tail_signs(weights):
    return [2 * sum(weights[j + 1 :]) - 1 for j in range(len(weights) - 1)]


def weight_derivatives(n, p):
    derivatives = []
    for k in range(n + 1):
        left = k * p ** (k - 1) * (1 - p) ** (n - k) if k else 0
        right = (n - k) * p**k * (1 - p) ** (n - k - 1) if k < n else 0
        derivatives.append(comb(n, k) * (left - right))
    return derivatives


def expected_dot(left, right):
    return sum((x * y for x, y in zip(left, right, strict=True)), Q(0)) / len(left)


def check_binomial_derivatives():
    for n in range(2, 9):
        signs = {p: tail_signs(binomial_weights(n, p)) for p in PARAMETERS}
        weights = {p: binomial_weights(n - 1, p) for p in PARAMETERS}
        derivatives = {}
        for p in PARAMETERS:
            differentiated = weight_derivatives(n, p)
            derivatives[p] = [2 * sum(differentiated[j + 1 :]) for j in range(n)]
            assert sum(signs[p]) / n == 2 * p - 1
            assert derivatives[p] == [2 * n * weight for weight in weights[p]]
            diagonal = expected_dot(derivatives[p], signs[p])
            assert diagonal == 2 * (2 * p - 1) * sum(w**2 for w in weights[p])

        for q in PARAMETERS[1:-1]:
            scores = [expected_dot(derivatives[p], signs[q]) for p in PARAMETERS]
            assert all(left > right for left, right in pairwise(scores))


def check_binomial_scores():
    for n in range(2, 9):
        fair_weights = binomial_weights(n, Q(1, 2))
        fair_signs = tail_signs(fair_weights)
        scale = expected_dot(fair_signs, fair_signs)
        gap = sum(
            left * right * abs(i - j)
            for (i, left), (j, right) in product(enumerate(fair_weights), repeat=2)
        )
        assert 0 < scale == 1 - 2 * gap / n
        assert (1 - scale) ** 2 <= Q(2, n)

    n = 10
    signs = {p: tail_signs(binomial_weights(n, p)) for p in PARAMETERS}
    scale = expected_dot(signs[Q(1, 2)], signs[Q(1, 2)])
    assert scale > Q(1, 2)
    thresholds = (Q(0), Q(1, 5) / scale, Q(1, 2) / scale)
    for p, q in product(PARAMETERS, repeat=2):
        m_p, m_q = 2 * p - 1, 2 * q - 1
        covariance = expected_dot(signs[p], signs[q]) - m_p * m_q
        if p in (0, 1) or q in (0, 1):
            assert covariance == 0
        else:
            assert covariance > 0
        for t, s in product(thresholds, repeat=2):
            breakpoints = sorted({Q(0), t, s, Q(1)})
            actual = Q(0)
            for start, end in pairwise(breakpoints):
                seed = (start + end) / 2
                row = signs[p] if seed <= t else [m_p] * n
                column = signs[q] if seed <= s else [m_q] * n
                actual += (end - start) * expected_dot(row, column)
            assert actual == m_p * m_q + min(t, s) * covariance
            if p == q == Q(1, 2) and t == s:
                assert actual == t * scale


def width(delta, r):
    return delta * r * (1 - r)


def ramp(delta, r):
    """Give each linear piece as its endpoints, constant and slope."""
    if r in (0, 1):
        return [(Q(0), Q(1), 2 * r - 1, Q(0))]
    g = width(delta, r)
    a, b = r - g, r + g
    return [(0, a, 1, 0), (a, b, r / g, -1 / g), (b, 1, -1, 0)]


def signal_dot(left, right):
    value = Q(0)
    for (a, b, c, d), (u, v, e, f) in product(left, right):
        start, end = max(a, u), min(b, v)
        if start < end:
            value += c * e * (end - start)
            value += Q(1, 2) * (c * f + d * e) * (end**2 - start**2)
            value += Q(1, 3) * d * f * (end**3 - start**3)
    return value


def ramp_cdf(delta, r, x):
    g = width(delta, r)
    u = (x - r) / g
    if u <= -1:
        return Q(0)
    if u >= 1:
        return Q(1)
    g_prime = delta * (1 - 2 * r)
    return (1 + u) / 2 + g_prime * (u**2 - 1) / 4


def integrate_cdf(delta, r, start, end):
    g = width(delta, r)
    cuts = [start, *(x for x in (r - g, r + g) if start < x < end), end]
    result = Q(0)
    for a, b in pairwise(cuts):
        samples = [ramp_cdf(delta, r, x) for x in (a, (a + b) / 2, b)]
        result += (b - a) * (samples[0] + 4 * samples[1] + samples[2]) / 6
    return result


def check_ramp_derivatives():
    deltas = (Q(1, 5), Q(3, 5), Q(1))
    for delta, r in product(deltas, PARAMETERS[1:-1]):
        g = width(delta, r)
        g_prime = delta * (1 - 2 * r)
        for u in (-1, Q(-1, 3), 0, Q(2, 3), 1):
            expanded = -(1 + g_prime * u) ** 2 / (2 * g) + delta * (1 - u**2) / 2
            coefficient = 1 - delta**2 + 3 * delta**2 * r * (1 - r)
            completed = -((u + g_prime) ** 2 + coefficient * (1 - u**2)) / (2 * g)
            assert expanded == completed <= 0
            if -1 < u < 1:
                assert completed < 0

        derivative = [(r - g, r + g, 1 / g - g_prime * r / g**2, g_prime / g**2)]
        assert signal_dot(derivative, ramp(delta, r)) == -2 * g_prime / 3
        for s in PARAMETERS[1:-1]:
            w = width(delta, s)
            derivative_score = 2 * (-1 + integrate_cdf(delta, r, s - w, s + w) / w)
            assert signal_dot(derivative, ramp(delta, s)) == derivative_score

    for delta, s in product(deltas, PARAMETERS[1:-1]):
        w = width(delta, s)
        derivatives = [integrate_cdf(delta, r, s - w, s + w) for r in PARAMETERS[1:-1]]
        assert all(left >= right for left, right in pairwise(derivatives))


def check_ramp_scores():
    for delta in (Q(1, 5), Q(3, 5), Q(1)):
        half_ramp = ramp(delta, Q(1, 2))
        value = signal_dot(half_ramp, half_ramp)
        assert value == 1 - delta / 3 >= Q(2, 3)
        for r in PARAMETERS:
            signal = ramp(delta, r)
            assert signal_dot(signal, ramp(delta, Q(1))) == 2 * r - 1
            assert signal_dot(signal, signal) == 1 - Q(4, 3) * width(delta, r)
            assert signal_dot(signal, half_ramp) <= value
            indicator = [(Q(0), r, Q(1), Q(0))]
            assert signal_dot(indicator, half_ramp) < value

        r = Q(2, 3)
        cut = r - width(delta, r)
        z = [(Q(0), cut, Q(1, 3), Q(0)), (cut, Q(1), Q(-2, 5), Q(0))]
        assert signal_dot(ramp(delta, r), z) > cut / 3


def check_path_floor():
    for index in range(121):
        v = Q(index, 120)
        s = (1 + v) / (1 + 3 * v)
        floor = v * (1 - v) / (1 + 3 * v)
        assert 0 <= s <= 1 and 0 <= floor <= Q(1, 9)
        assert v**2 + (3 * floor - 1) * v + floor == 0
        for r in (*PARAMETERS, s):
            value = (1 - r) ** 2 - 2 * r * (1 - r) * v + r**2 * v
            assert value == floor + (1 + 3 * v) * (r - s) ** 2


if __name__ == "__main__":
    check_binomial_derivatives()
    check_binomial_scores()
    check_ramp_derivatives()
    check_ramp_scores()
    check_path_floor()
    print("Binomial kernels, ramp derivatives, payoffs and path floors passed.")
