"""Exact Lorentz-form and inverse-word checks for reversible bit realizations."""

import sympy as sp


def word(letters, matrices):
    """Chronological word product."""
    result = sp.eye(matrices[0].rows)
    for letter in letters:
        result = matrices[int(letter)] * result
    return result


def positive_scalar_multiple(left, right):
    ratio = left * right.inv()
    scale = sp.simplify(ratio[0, 0])
    assert scale.is_positive and ratio == scale * sp.eye(ratio.rows)
    return scale


def orbit_basis(seed, matrices):
    basis = []
    todo = [seed]
    while todo:
        candidate = todo.pop()
        if sp.Matrix.hstack(*basis, candidate).rank() > len(basis):
            basis.append(candidate)
            todo.extend(matrix * candidate for matrix in matrices)
    return sp.Matrix.hstack(*basis)


def multiplier(matrix):
    return sp.Abs(matrix.det()) ** sp.Rational(2, matrix.rows)


def solve_form(e, tau, a, b):
    """Solve the algebraic equality part of the criterion."""
    n = e.rows
    unknowns = tuple(sp.symbols(f"q:{n * (n + 1) // 2}"))
    entries = iter(unknowns)
    q = sp.zeros(n)
    for i in range(n):
        for j in range(i, n):
            q[i, j] = q[j, i] = next(entries)
    f = tau * a.inv()
    equations = list(q * e - f.T)
    for action in (a, b):
        equations.extend(action.T * q * action - multiplier(action) * q)
    solutions = sp.linsolve(equations, unknowns)
    if solutions == sp.EmptySet:
        return None
    solution, = solutions
    assert not any(coefficient.free_symbols for coefficient in solution)
    return q.subs(dict(zip(unknowns, solution, strict=True))).applyfunc(sp.simplify)


def check_form(q, e, tau, a, b):
    f = tau * a.inv()
    assert q == q.T and q.det() != 0 and q * e == f.T
    assert (e.T * q * e)[0] == 1
    for action in (a, b):
        assert (action.T * q * action - multiplier(action) * q).applyfunc(sp.simplify) == sp.zeros(q.rows)
        image = action * e
        assert sp.simplify((image.T * q * image)[0]).is_positive
        assert sp.simplify((f * image)[0]).is_positive
    directions = sp.Matrix.hstack(*f.nullspace())
    euclidean = -directions.T * q * directions
    assert all(sp.simplify(euclidean[:j, :j].det()).is_positive for j in range(1, q.rows))
    dual_square = sp.simplify((tau * q.inv() * tau.T)[0])
    assert dual_square.is_positive and (tau * e)[0].is_positive
    return dual_square


def run_certificate(probabilities):
    """Input P[0^i] for i=0,...,2r-1, in minimal rank r>=2 under the reversibility promise."""
    n = len(probabilities) // 2
    assert n >= 2 and len(probabilities) == 2*n
    moments = tuple(sp.sympify(p) * 2**i for i, p in enumerate(probabilities))
    hankel = sp.Matrix(n, n, lambda i, j: moments[i+j])
    coefficients = hankel.inv() * sp.Matrix(moments[n:])
    a = sp.Matrix.hstack(sp.eye(n)[:, 1:], coefficients)
    tau = sp.Matrix([moments[:n]])
    f = tau * a.inv()
    alpha = 1 / (f * a.inv())[0, 0]
    assert f[0, 0] == 1 and 0 < alpha < 1
    q = sp.Matrix(n, n, lambda i, j: alpha**min(i, j) * f[0, abs(i-j)])
    if a.T * q * a != alpha * q:
        return None
    directions = sp.Matrix.hstack(*f.nullspace())
    gram = -directions.T * q * directions
    if any(gram[:j, :j].det() <= 0 for j in range(1, n)):
        return None
    return q


def check_case(e, tau, a, b, inverse_a, inverse_b):
    n = e.rows
    assert (tau * e)[0] == 1 and a + b == 2 * e * tau
    assert a.det() != 0 and b.det() != 0
    scales = tuple(positive_scalar_multiple(word(w, (a, b)), g.inv())
                   for w, g in ((inverse_a, a), (inverse_b, b)))
    assert orbit_basis(e, (a, b)).cols == n
    assert orbit_basis(tau.T, (a.T, b.T)).cols == n
    f = tau * a.inv()
    c = b * a.inv()
    assert (f * e)[0] == 1 and c == 2 * e * f - sp.eye(n) and c * c == sp.eye(n)
    columns = sp.Matrix.hstack(*(a**i * e for i in range(n)))
    prob = [(tau * a**i * e)[0] / 2**i for i in range(2*n)]
    certificate = run_certificate(prob)
    expected = solve_form(e, tau, a, b)
    assert certificate == (None if expected is None else columns.T * expected * columns)
    return scales


def symmetric_coordinates(matrix):
    return sp.Matrix([matrix[0, 0], matrix[1, 1], matrix[0, 1]])


def qubit(t):
    raw_a = sp.Matrix([[-1, -t], [3 / t, -1]])
    raw_b = raw_a * sp.Matrix([[0, -1], [1, 0]])
    initial = raw_a * raw_a.T
    norm = sp.trace(initial)
    basis = (sp.diag(1, 0), sp.diag(0, 1), sp.Matrix([[0, 1], [1, 0]]))
    matrices = tuple(sp.Matrix.hstack(*(symmetric_coordinates(k * x * k.T) for x in basis)) * 2 / norm
                     for k in (raw_a, raw_b))
    e = symmetric_coordinates(initial / norm)
    tau = sp.Matrix([[1, 1, 0]])
    q = (norm**2 / 16) * sp.Matrix([[0, sp.Rational(1, 2), 0],
                                   [sp.Rational(1, 2), 0, 0], [0, 0, -1]])
    return e, tau, *matrices, q


def rank_three():
    for t in (sp.Rational(3, 2), sp.Rational(5, 3), sp.Rational(7, 4), sp.Rational(2)):
        e, tau, a, b, expected = qubit(t)
        scales = check_case(e, tau, a, b, "00", "00100")
        q = solve_form(e, tau, a, b)
        assert q == expected
        dual = check_form(q, e, tau, a, b)
        print(f"one-bit t={t}: rank 3; inverse scales={scales}; dual Lorentz square={dual}")

    e = sp.Matrix([1, 0, 0])
    tau = sp.Matrix([[6, 7, 1]]) / 6
    aa = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    bb = sp.Matrix([[12, 14, 1], [-1, 0, 0], [0, -1, 0]])
    a, b = aa / 6, bb / 6
    scales = check_case(e, tau, a, b, "00", "00100")
    assert solve_form(e, tau, a, b) is None
    assert tau * a.inv() == sp.Matrix([[1, 6, 7]])
    z = sp.Symbol("z")
    polynomial = bb.charpoly(z).as_expr()
    assert polynomial == z**3 - 12 * z**2 + 14 * z - 1
    assert polynomial.subs(z, 1) == 2 and polynomial.subs(z, -1) == -28
    print(f"no-qubit: rank 3; inverse scales={scales}; no form (cycle requires equal off-diagonals)")
    print(f"  Independent obstruction: determinant-one rescaling of B has no eigenvalue ±1: {polynomial}")


def rational_example(n):
    """Conjugate a finite-order signed spatial cycle by a rational boost."""
    m = n - 1
    rotation = sp.zeros(m)
    for j in range(m - 1):
        rotation[j + 1, j] = 1
    rotation[0, m - 1] = -1
    boost = sp.eye(n)
    boost[:2, :2] = sp.Matrix([[5, 4], [4, 5]]) / 3
    action = boost * sp.diag(1, rotation) * boost.inv()
    e = sp.eye(n)[:, 0]
    f = e.T
    scale = 1 / (f * action * e)[0]
    a = scale * action
    c = sp.diag(1, *([-1] * m))
    b = c * a
    tau = f * a
    assert a ** (2 * m) == scale ** (2 * m) * sp.eye(n)
    assert orbit_basis(e, (a,)).cols == n
    prefix = "0" * (2 * m - 1)
    check_case(e, tau, a, b, prefix, prefix + "1" + prefix)
    q = solve_form(e, tau, a, b)
    assert q == c
    dual = check_form(q, e, tau, a, b)
    print(f"rational rank {n}: A scale={scale}; projective A order={2*m}; dual square={dual}")
    return e, tau, a, b, scale


def classical_two_state(e, tau, a, b):
    rays = sp.Matrix([[1, 1], [1, -1]])
    gauge = sp.diag(*(tau * rays))
    transform = gauge * rays.inv()
    initial = transform * e
    zero, one = (transform * action * transform.inv() / 2 for action in (a, b))
    assert all(value >= 0 for matrix in (zero, one) for value in matrix)
    assert all(value >= 0 for value in initial) and sum(initial) == 1
    assert sp.ones(1, 2) * (zero + one) == sp.ones(1, 2)
    assert (zero + one) * initial == initial
    print(f"rank 2: exact two-state HMM, initial={tuple(initial)}, zero={zero.tolist()}")


def clifford_four_spatial(e, tau, a, b, scale):
    eye = sp.eye(2)
    x = sp.Matrix([[0, 1], [1, 0]])
    y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    z = sp.diag(1, -1)
    gamma = tuple(sp.kronecker_product(*pair) for pair in ((x, eye), (y, eye), (z, x), (z, y)))
    identity = sp.eye(4)
    for i, first in enumerate(gamma):
        for j, second in enumerate(gamma):
            assert first * second + second * first == (2 * identity if i == j else sp.zeros(4))
    u = identity
    for first, second in zip(gamma, gamma[1:]):
        u *= (identity + second * first) / sp.sqrt(2)
    boost = (2 * identity + gamma[0]) / sp.sqrt(3)
    inverse_boost = (2 * identity - gamma[0]) / sp.sqrt(3)
    k_a = (sp.sqrt(scale) * boost * u * inverse_boost).applyfunc(sp.simplify)
    parity = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    k_b = parity * k_a
    basis = (identity, *gamma)

    def s(vector):
        return sum((value * matrix for value, matrix in zip(vector, basis, strict=True)), sp.zeros(4)) / 4

    for k, action in ((k_a, a), (k_b, b)):
        for i, matrix in enumerate(basis):
            assert (k * matrix * k.adjoint() / 4 - s(action[:, i])).applyfunc(sp.simplify) == sp.zeros(4)
    weight = (k_a.adjoint() * k_a).applyfunc(sp.simplify)
    assert weight == 4 * s(tau.T)
    total = (k_a.adjoint() * weight * k_a + k_b.adjoint() * weight * k_b) / 2
    assert (total - weight).applyfunc(sp.simplify) == sp.zeros(4)
    assert (s((a + b) * e) / 2 - s(e)).applyfunc(sp.simplify) == sp.zeros(4)
    print("rank 5: verified a dimension-4 Clifford lift on all 10 letter/basis pairs and weighted normalization")


if __name__ == "__main__":
    rank_three()
    e, tau, a, b, scale = rational_example(2)
    classical_two_state(e, tau, a, b)
    for n in (4, 5, 6):
        e, tau, a, b, scale = rational_example(n)
        if n == 5:
            clifford_four_spatial(e, tau, a, b, scale)
