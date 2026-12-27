"""Exact small matrix checks for exact-obstruction.tex. No sampling."""

from itertools import product

import numpy as np


def transpose_part(x, dimensions, positions):
    n = len(dimensions)
    permutation = list(range(2 * n))
    for i in positions:
        permutation[i], permutation[i + n] = permutation[i + n], permutation[i]
    return x.reshape(dimensions * 2).transpose(permutation).reshape(x.shape)


def fourth_moment():
    # X1 is a qubit, X2 a qubit and Y has dimension two.
    # Bell ancilla on X2,Y. Apply a CNOT from X1 to Y.
    # Omit the common 1/sqrt(2) factor.
    shapes = (2, 2, 2)
    v = np.zeros((2, 8), dtype=np.int64)
    for bit, a in product(range(2), repeat=2):
        v[bit, 4*bit + 2*a + (bit ^ a)] = 1
    assert np.array_equal(v @ v.T, 2*np.eye(2))
    h = {}
    f = {}
    for i, j in product(range(2), repeat=2):
        rho = np.outer(v[i], v[j])
        h[i, j] = transpose_part(rho, shapes, [1])
        sigma = transpose_part(rho, shapes, [2])
        f[i, j] = transpose_part(sigma, shapes, [0])
        assert np.array_equal(h[i, j].T, f[i, j])
    moment = np.linalg.matrix_power(h[0, 0], 4).trace()
    assert moment == 4
    for word in product(h.keys(), repeat=4):
        forward = np.eye(8, dtype=np.int64)
        reverse = forward.copy()
        for pos in word:
            forward = forward @ h[pos]
            reverse = f[pos] @ reverse
        match = all(word[i-1][1] == word[i][0] for i in range(4))
        assert forward.trace() == reverse.trace() == (moment if match else 0)
    word = [(0, 1), (1, 1), (1, 1), (1, 0)]
    assert any(word[i-1][0] != word[i][1] for i in range(4))
    assert (f[1, 0] @ f[1, 1] @ f[1, 1] @ f[0, 1]).trace() == moment
    # Thus this example cannot satisfy all hypotheses of Theorem 1.
    print("Fourth moment, transpose reversal and all 256 words verified.")


def shadow(d):
    # Dephasing, shadow = diagonal projection. Apply a permutation of
    # the environment basis to check ordering of all contractions.
    v = np.zeros((d, d, d), dtype=np.int64)
    c = np.zeros((d, d, d, d), dtype=np.int64)
    shadow_matrix = np.zeros_like(c)
    for i in range(d):
        a = (i+1) % d
        v[i, a, i] = 1
        c[i, a, i, a] = 1
        shadow_matrix[i, i, a, a] = 1
    left = np.einsum("ixky,jya->ijxka", c, v)
    right = np.einsum("kjxy,iya->ijxka", shadow_matrix, v)
    assert np.array_equal(left, right)
    assert np.array_equal(np.einsum("ijxja->ixa", left), v)
    choi = np.einsum("ixa,jxb->aibj", v, v)
    assert np.array_equal(np.einsum("ijxka,ljxkb->ailb", left, left), choi)
    assert np.array_equal(np.einsum("ijxka,ilxkb->ajlb", left, left), choi)
    print("Shadow lift and both marginals verified, d =", d)


def ppt(d):
    # Wu certificate K for a dephasing channel, supported on i=j=k.
    k = np.zeros((d,)*6, dtype=np.int64)
    for i in range(d):
        k[(i,)*6] = 1
    identity = np.eye(d, dtype=np.int64)
    assert np.array_equal(np.einsum("ijjlmm->il", k), identity)
    assert np.array_equal(np.einsum("ijkljk->il", k), identity)
    assert np.array_equal(k.swapaxes(0, 3), k)
    print("Generalized PPT compression and full effect verified, d =", d)


if __name__ == "__main__":
    fourth_moment()
    for dim in (2, 3, 5):
        shadow(dim)
        ppt(dim)
