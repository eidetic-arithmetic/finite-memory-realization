"""Fast exact finite controls for the changing-clock obstruction.

The implicit Hessian and high-bias balance include floating-point samples.
The analytic smoothing and compactness arguments are in the paper.
"""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import asin, comb, isclose, pi, sin, sqrt


def rank(rows):
    pivots = {}
    for current in rows:
        row = list(map(F, current))
        for index, pivot in sorted(pivots.items()):
            value = row[index]
            if value:
                row = [a - value*b for a, b in zip(row, pivot, strict=True)]
        index = next((i for i, value in enumerate(row) if value), None)
        if index is not None:
            pivots[index] = tuple(value / row[index] for value in row)
    return len(pivots)


def horn_lines():
    """Test both roots on each plane by two exact quadratic remainders."""
    c = (5, 6, 7, 8, 9)
    constraints = []
    discriminants = []
    for i in range(5):
        j, k = (i+1) % 5, (i+2) % 5
        a, b = F(c[i], c[j]), F(c[k], c[j])
        # Set x_i=1, x_k=t; eliminate x_j using the hyperplane.
        vertex = [(F(0), F(0))] * 5
        vertex[i], vertex[j], vertex[k] = (F(1), F(0)), (-a, -b), (F(0), F(1))
        q0, q1, q2 = 1-a*a, -2*a*b, 1-b*b
        discriminant = q1*q1 - 4*q0*q2
        assert q0 and q2 and discriminant == 4*(a*a + b*b - 1) > 0
        discriminants.append(discriminant)
        # Both roots are finite and nonzero; x_j cannot be zero on
        # either root because then x_i^2+x_k^2 would have to vanish.
        remainders = []
        for u, v in combinations_with_replacement(vertex[:4], 2):
            constant, linear, quadratic = u[0]*v[0], u[0]*v[1]+u[1]*v[0], u[1]*v[1]
            remainders.append((constant - quadratic*q0/q2, linear - quadratic*q1/q2))
        constraints.extend(zip(*remainders, strict=True))
    assert rank(constraints) == 10
    # Along t=t0+s, K=q(t)^2 has leading coefficient q'(t0)^2=discriminant.
    print(f"Horn: ten distinct zero lines, quadratic evaluation rank 10, contact coefficients {discriminants}")


def evaluate_polynomial(roots, point):
    value = 1
    for root in roots:
        value *= point-root
    return value


def hessian_table(diagonal, correction):
    return [[-(diagonal[i] if i == j else 0)-correction for j in range(len(diagonal))]
            for i in range(len(diagonal))]


def hessian_cases():
    counts = {8: 0, 9: 0, 10: 0}
    for degree in range(4):
        for roots in combinations(range(1, 12), degree):
            values = [evaluate_polynomial(roots, point) for point in range(1, 12)]
            diagonal, correction = values[:-1], values[-1]
            zeros = diagonal.count(0)
            actual = rank(hessian_table(diagonal, correction))
            if not correction:
                assert actual == 10-zeros >= 8
            elif zeros:
                assert actual == 11-zeros >= 8
            else:
                assert actual >= 9
            counts[actual] += 1
    assert rank(hessian_table((10,)*10, -1)) == 9  # general no-zero-diagonal edge case
    assert counts[8] > 0
    # Simpler comparison construction with five rows and twelve free directions.
    assert min(sum(evaluate_polynomial(roots, point) != 0 for point in range(1,13))
               for roots in combinations(range(1,13), 4)) == 8
    print(f"Hessian: {sum(counts.values())} root patterns with ranks {counts}; rank-eight cases attained")


def frequency_ball(d, degree):
    """Count vectors by their support and total occupied radius."""
    by_total = [1]
    for radius in range(1, degree+1):
        by_total.append(sum(2**j * comb(d,j) * comb(radius-1,j-1) for j in range(1, radius+1)))
    return sum(by_total)


def frequency_checks():
    for coordinates, expected in ((14, 29961), (17, 63241)):
        block = frequency_ball(coordinates, 4)
        assert block == expected == sum(2**j * comb(coordinates,j) * comb(4,j) for j in range(5))
        signed = 2*block-1
        stationary = signed+3
        one_dependent = 1+5+3*(signed-1)
        print(f"{coordinates} angles per block: {block} frequencies; rank bounds {stationary}, {one_dependent}")
    assert (2*29961-1+3, 1+5+3*(2*29961-2)) == (59924, 179766)
    assert (2*63241-1+3, 1+5+3*(2*63241-2)) == (126484, 379446)


def graph(z):
    c = [2*sin(value/2)**2 for value in z]
    target = sum(map(sin, z))-sum(c)
    x0 = pi/4+asin((target-1)/sqrt(2))
    x0_deficit = 2*sin(x0/2)**2
    remainder = [
        asin(-sum(j**power * offset for j, offset in enumerate(c, start=1))-11**power*x0_deficit)
        for power in range(1, 4)
    ]
    return (x0, *remainder)


def sample_graph():
    for direction in ((1,)*10, tuple((-1)**i for i in range(10)), tuple(i % 3-1 for i in range(10))):
        h = 1e-4
        high, low = graph(tuple(h*x for x in direction)), graph(tuple(-h*x for x in direction))
        computed = tuple((x+y)/(h*h) for x, y in zip(high, low, strict=True))
        exact = tuple(-sum(j**power * x*x for j, x in enumerate(direction, start=1))
                      -11**power*sum(direction)**2 for power in range(4))
        assert all(isclose(a, b, rel_tol=1e-5, abs_tol=1e-5) for a, b in zip(computed, exact, strict=True))
    print("Sample implicit graph: three centered numeric Hessian checks")


def balance():
    for ratio in (F(8, 7), F(3, 2), F(12, 5), F(3), F(40)):
        lam = 1/(1+ratio)
        mu = lam*ratio
        b = (mu-lam)/2
        gap = lam*ratio*(ratio-1)/(1+ratio*ratio)
        assert 0 < gap < lam and 2*gap < mu-lam
        assert gap == b*(1-4*b*b)/(1+4*b*b)
        assert (mu+gap)/(lam-gap) == ratio**2
        eta = gap*F(99, 100)
        growth = (mu+eta)/(lam-eta)
        degree = 2
        # delta=1/degree gives (mu+eta)/(lam-eta)<a^(8-2 delta).
        while growth**(2*degree) >= ratio**(4*degree-1):
            degree *= 2
        assert growth**(2*degree) < ratio**(4*degree-1)
        c = 1/(lam*lam+mu*mu)
        assert c*mu*mu-mu == gap and lam-c*lam*lam == gap
        assert (2*c*lam >= 1) == (ratio**2-2*ratio-1 <= 0)
    # The high branch has an interior minimum at (sqrt(2)-1)U,
    # and the endpoint and minimum magnitudes agree identically.
    root = sqrt(2)
    for upper in (.71, .8, .99):
        c = (1+root)/(2*upper)
        turn = 1/(2*c)
        assert 1-upper <= turn <= upper
        assert isclose(c*upper**2-upper, 1/(4*c), rel_tol=1e-14)
        assert isclose(c*upper**2-upper, (root-1)*upper/2, rel_tol=1e-14)
    print("Exact dilation margins and low-branch balances at five rates; sample high-branch checks")


if __name__ == "__main__":
    horn_lines()
    hessian_cases()
    frequency_checks()
    sample_graph()
    balance()
