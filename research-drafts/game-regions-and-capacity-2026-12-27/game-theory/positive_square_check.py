"""Finite-matrix regression checks for the positive square readout."""

import numpy as np


def adjoint(matrix):
    return matrix.conj().T


def conjugate(matrix, unitary):
    return unitary @ matrix @ adjoint(unitary)


def commutator(first, second):
    return first @ second - second @ first


def reflection_basis(size):
    return np.array([
        [(-1) ** ((row & col).bit_count()) for col in range(size)]
        for row in range(size)
    ]) / np.sqrt(size)


def random_hermitian(rng, dimension):
    matrix = rng.standard_normal((dimension, dimension))
    matrix = matrix + 1j * rng.standard_normal((dimension, dimension))
    hermitian = (matrix + adjoint(matrix)) / 2
    return hermitian / np.linalg.norm(hermitian, ord=2)


def random_rotation(rng, dimension, step):
    eigenvalues, basis = np.linalg.eigh(random_hermitian(rng, dimension))
    return (basis * np.exp(1j * step * eigenvalues)) @ adjoint(basis)


def pinching(partition, matrix):
    return sum(cell @ matrix @ cell for cell in partition)


def check_affine_row():
    size = 4
    walsh = reflection_basis(size)
    coordinates = [np.outer(col, col) for col in np.eye(size)]
    p_plus = np.kron(np.outer(walsh[:, 0], walsh[:, 0]), np.eye(2))
    p_minus = np.kron(np.outer(walsh[:, 2], walsh[:, 2]), np.eye(2))
    first = np.diag([1, 0])
    second = np.full((2, 2), 0.5)
    for terms in ([first, second, second, first], [first, second, first, first]):
        signed_row = terms[0] + terms[1] - terms[2] - terms[3]
        d = sum(np.kron(cell, term) for cell, term in zip(coordinates, terms))
        for index, coordinate in enumerate(coordinates):
            e = np.kron(coordinate, np.eye(2))
            target = (-1) ** (index >> 1) * np.kron(coordinate, signed_row) / size**2
            assert np.allclose(e @ p_plus @ d @ p_minus @ e, target)
        if np.allclose(signed_row, 0):
            complement = np.eye(2 * size) - d
            values, vectors = np.linalg.eigh(d @ p_minus @ d
                                            + complement @ p_minus @ complement)
            occupied = vectors[:, values > 1e-10]
            guard = occupied @ adjoint(occupied)
            assert np.allclose(guard @ p_minus, p_minus)
            assert np.allclose(guard @ p_plus, 0)
            assert np.allclose(commutator(guard, d), 0)


def agreement_errors(step):
    """Perturb the physical partitions independently in a nontracial state."""
    rng = np.random.default_rng(91)
    size, base_dimension = 8, 4
    dimension = size * base_dimension
    identity = np.eye(dimension)
    base_identity = np.eye(base_dimension)
    x = np.kron(np.eye(2), np.array([[0, 1], [1, 0]]))
    z = np.kron(np.eye(2), np.diag([1, -1]))
    base_signs = [x, -x, z, -z] + [base_identity] * 4
    signs = [np.kron(np.eye(size), sign) for sign in base_signs]
    exact_e = [
        np.kron(np.outer(col, col), base_identity)
        for col in reflection_basis(size).T
    ]
    cols = [
        [np.kron(np.outer(col, col), (base_identity + sign) / 2)
         for col in np.eye(size)]
        for sign in base_signs
    ]
    rows = [[cols[w ^ r][w] for w in range(size)] for r in range(size)]
    exact_u = [2 * sum(row) - identity for row in rows]
    exact_f = [[u @ e @ u for e in exact_e] for u in exact_u]

    s = np.kron(np.eye(size), np.diag([0.4, 0.4, 1.6, 1.6]))
    s = s + step * random_hermitian(rng, dimension)
    assert np.linalg.eigvalsh(s).min() > 0
    s = s / np.linalg.norm(s)
    density = s @ s

    def expectation(matrix):
        return np.trace(density @ matrix)

    def perturb_partition(partition):
        unitary = random_rotation(rng, dimension, step)
        return [conjugate(cell, unitary) for cell in partition]

    e_cells = perturb_partition(exact_e)
    f_rows = [perturb_partition(partition) for partition in exact_f]
    rows = [perturb_partition(partition) for partition in rows]
    cols = [perturb_partition(partition) for partition in cols]
    signs = [conjugate(sign, random_rotation(rng, dimension, step)) for sign in signs]
    mu = sum(signs) / size
    b = pinching(e_cells, mu)
    u_rows = [2 * sum(row) - identity for row in rows]
    mean_u = sum(u_rows) / size
    d_rows = [pinching(e_cells, u) for u in u_rows]
    agreement = sum(
        expectation(e @ f).real
        for partition in f_rows
        for e, f in zip(e_cells, partition)
    ) / size
    target = expectation(mu @ mu).real

    for f_row, u in zip(f_rows, u_rows):
        g_row = [u @ e @ u for e in e_cells]
        diffs = [f - g for f, g in zip(f_row, g_row)]
        product = sum(f @ g for f, g in zip(f_row, g_row))
        k = (product - adjoint(product)) / 2
        squared_diffs = sum(diff @ diff for diff in diffs)
        for g, diff in zip(g_row, diffs):
            rhs = diff + diff @ (product - identity)
            rhs = rhs + commutator(squared_diffs, g) / 2
            assert np.allclose(commutator(k, g), rhs, atol=2e-12, rtol=0)

    for r, row in enumerate(rows):
        for w, cell in enumerate(row):
            assert np.linalg.norm(cell - cols[w ^ r][w], ord=2) <= 4 * step + 1e-12
    for sign, partition in zip(signs, cols):
        assert np.linalg.norm(sum(partition) - (identity + sign) / 2,
                              ord=2) <= 4 * step + 1e-12

    return np.array([
        agreement - target,
        expectation(b @ (mean_u - mu)).real,
        expectation((sum(d_rows) / size - b) @ b).real,
        expectation(b @ mu).real - target,
    ])


def check_cross_polarization():
    rng = np.random.default_rng(311)
    dimension = 5
    p = np.diag([1, 1, 0, 0, 0])
    a_x, a_y, b_x, b_y = [
        conjugate(p, random_rotation(rng, dimension, 0.8)) for _ in range(4)
    ]
    s = np.diag([0.05, 0.13, 0.4, 0.9, 1.8])
    s = s / np.linalg.norm(s)
    cross = np.trace(s @ a_x @ s @ b_y + s @ a_y @ s @ b_x).real / 2
    same = np.trace(s @ s @ (a_x @ a_y + b_x @ b_y)).real / 2
    first = a_x @ s - s @ b_x
    second = a_y @ s - s @ b_y
    assert np.isclose(cross - same, -np.vdot(first, second).real / 2)


def main():
    check_affine_row()
    assert np.max(np.abs(agreement_errors(0))) < 2e-12
    steps = [1e-2, 1e-3, 1e-4]
    errors = np.array([np.abs(agreement_errors(step)) for step in steps])
    ratios = errors / np.square(steps)[:, None]
    assert np.max(ratios) < 2
    assert np.max(ratios[0]) > 1e-4
    check_cross_polarization()
    print(f"Positive square checks passed. Largest scaled error {np.max(ratios):.6g}.")


if __name__ == "__main__":
    main()
