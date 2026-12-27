"""Check the rational bounds and interpolation identities in mountain-pass.tex."""

from fractions import Fraction as Q
from itertools import product


SCALE_COUNT = 4
LATTICE_COUNT = 9**17
N = SCALE_COUNT * LATTICE_COUNT
M = 10**9 * N**2
A = Q(1, 1000)
DELTA = A**2 / (10**8 * M)
B = A + DELTA
C = A + 2 * DELTA


def check_flat_extension():
    residue_square_sum = sum(Q(1, 2) ** j for j in range(8)) / (1 - Q(1, 16)) ** 2
    assert (1 + residue_square_sum) / 64 == Q(49, 960) < Q(1, 16)

    sqrt_two_lower = Q(7, 5)
    pi_upper = Q(22, 7)
    assert sqrt_two_lower**2 < 2
    assert sqrt_two_lower - (pi_upper + 2) / 15 > 1

    assert 16 - 4 == 12 and 96 + 4 == 100
    assert 2 ** (SCALE_COUNT - 1) <= Q(100, 12) < 2**SCALE_COUNT
    assert 17 < (2 * 3) ** 2
    assert 24 <= 32 - 3 and 64 + 3 <= 72
    assert 2 * Q(8, 7) < 3
    assert 15 * Q(8, 7) ** 2 + Q(4, 7) < 21

    nearest_value_bound = 128 * (2 + Q(9, 12)) ** 2
    assert nearest_value_bound == 968
    assert 420_000 * nearest_value_bound * N + 360_000 * nearest_value_bound * N**2 < M


def check_body_bounds():
    assert 0 < DELTA < min(A**2, A / 4)
    assert B < Q(1, 2)
    assert 2 * A * (2 * A - C) / (1 - 2 * A) > DELTA
    assert A - DELTA - 4 * A**2 - A / 50 > A / 2
    assert A / 100 < Q(1, 300) ** 2
    assert C < Q(1, 25) ** 2
    assert 2 * A + Q(6, 300) + Q(1, 25) < 1
    assert 100 / A <= (2 / A) ** 2

    ratio_norm = 4 * (4 + 6) * 3
    lower_norm_in_units_of_m_delta = 2 + 4 * 2 * ratio_norm
    assert lower_norm_in_units_of_m_delta <= 1000
    assert 4 * 1002 * 3 <= 13_000
    hermite_norm_in_units_of_m_delta = 4 * 4 * 6 * (2 * 10**4)
    assert hermite_norm_in_units_of_m_delta <= 2 * 10**6
    assert 8 * 10**6 * M * DELTA / A**2 < 1

    # A rational join parameter gives an exact check of the matching identity.
    join = A + A**2 / 2
    increment = join * (join - A) / (1 + join)
    ceiling = A + 2 * increment
    assert A < ceiling < join < 2 * A
    assert join * (join - ceiling) / (1 - join) == increment
    assert 2 * (join - ceiling) / (1 - join) == 2 * increment / join
    for step in (Q(0), Q(1, 3), Q(1)):
        position = join + step * (1 - join)
        outer_derivative = 2 * position - 2 * (1 - position) * (
            ceiling - join**2
        ) / (1 - join) ** 2
        assert outer_derivative > 0


def check_hermite_piece(start, end, slope_start, slope_end):
    increment = end - start
    quadratic = 3 * increment - 2 * slope_start - slope_end
    cubic = -2 * increment + slope_start + slope_end
    assert start + slope_start + quadratic + cubic == end
    assert slope_start + 2 * quadratic + 3 * cubic == slope_end
    bernstein_middle = 3 * increment - slope_start - slope_end
    assert 2 * quadratic == -2 * slope_start + 2 * bernstein_middle
    assert 3 * cubic == slope_start - 2 * bernstein_middle + slope_end
    assert min(slope_start, bernstein_middle, slope_end) >= 0
    assert (max(slope_start, bernstein_middle, slope_end) > 0) == (increment > 0)


def check_stationary_value_formulas():
    levels = (A, A + DELTA / 2, B)
    for pivot, g_lower, g_upper in product(levels, repeat=3):
        if not g_lower <= pivot <= g_upper:
            continue
        for w, z in product((Q(0), Q(1, 8), Q(1)), (Q(-1), Q(0), Q(1, 2), Q(1))):
            lower = g_lower + (pivot - g_lower) * (z * w + z**3) / (1 + w)
            derivative_z = (pivot - g_lower) * (w + 3 * z**2) / (1 + w)
            assert A - DELTA <= lower <= pivot <= g_upper <= B
            assert derivative_z >= 0
            if z == 1:
                assert lower == pivot
            if g_lower < pivot and derivative_z == 0:
                assert w == z == 0 and lower == g_lower
            gap = g_upper - lower
            alpha = gap * w / (4 * (1 + w))
            assert 0 <= alpha <= gap / 4 <= DELTA / 2
            assert (alpha == 0) == (w == 0 or gap == 0)
            check_hermite_piece(lower, g_upper, Q(0), alpha)
            check_hermite_piece(g_upper, C, alpha, DELTA)


def dot(left, right):
    return sum(x * y for x, y in zip(left, right, strict=True))


def check_public_kernel():
    actions = [
        (Q(1), Q(0), Q(0)),
        (Q(-1), Q(0), Q(0)),
        (Q(1, 4), Q(1, 3), Q(-1, 5)),
        (Q(0), Q(1, 4), Q(3, 4)),
    ]
    seeds = [(1, first, second) for first, second in product((-1, 1), repeat=2)]
    for left, right in product(actions, repeat=2):
        raw = [(dot(left, seed), dot(right, seed)) for seed in seeds]
        assert all(max(abs(x), abs(y)) <= 1 for x, y in raw)
        assert sum(x * y for x, y in raw) / len(seeds) == dot(left, right)

    for mass_plus in (Q(0), Q(1, 5), Q(1, 2), Q(1)):
        mean = mass_plus - (1 - mass_plus)
        assert (1 + mean) / 2 == mass_plus
        for deviation in (Q(-1), Q(-1, 2), Q(0), Q(1)):
            assert mass_plus * deviation <= mass_plus


def check_positive_bridge():
    for value in (A, B, Q(1, 2), Q(9, 10)):
        for weight in (Q(0), Q(1, 4), Q(1, 1) / (1 + value), Q(1)):
            bound = (1 - weight) ** 2 - 2 * weight * (1 - weight) * value
            bound += weight**2 * value
            certificate = (1 - weight - weight * value) ** 2
            certificate += weight**2 * value * (1 - value)
            assert bound == certificate > 0


if __name__ == "__main__":
    check_flat_extension()
    check_body_bounds()
    check_stationary_value_formulas()
    check_public_kernel()
    check_positive_bridge()
    print("Exact bounds, Hermite identities, public simulation and positive bridge passed.")
