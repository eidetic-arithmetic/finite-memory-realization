"""Finite diagnostics for bipartite-audit.tex. These do not test an asymptotic rate."""
from fractions import Fraction as F
from itertools import combinations, product

import numpy as np


def sixth_difference_constants():
    beta = F(6, 7)**4
    for base in (1 - F(6, 7)*beta, 1 - F(6, 7)*beta*(1-beta), F(31, 49)):
        assert base**10 * 7 <= 1
    # Exponents are in units of N/10**6.
    target, a, t = 1, 10, 1000
    b = a + 2*target
    r = 500000 - target - a
    assert min(F(a, 10), F(t, 10)-b, F(r, 10)-b-36*t-4*a) >= target
    print("Three rational bounds for the fifth-product probability passed")


def lowering_recursion():
    # Shape (2,1,0) in (C^3)^3. Two distinct descendants have weight (1,1,1).
    indices = list(product(range(3), repeat=3))
    eye = np.eye(27, dtype=np.int64)
    units = {}
    for i, j in product(range(3), repeat=2):
        a = np.zeros_like(eye)
        for col, w in enumerate(indices):
            for p in range(3):
                if w[p] == j:
                    a[indices.index(w[:p] + (i,) + w[p+1:]), col] += 1
        units[i, j] = a
    top = eye[indices.index((0, 0, 1))] - eye[indices.index((1, 0, 0))]
    shape = (2, 1, 0)
    pairs = list(combinations(range(3), 2))
    first = units[2, 0] @ top
    second = units[2, 1] @ units[1, 0] @ top
    assert (first @ first)*(second @ second) > (first @ second)**2

    def check(v):
        words = [indices[j] for j in np.flatnonzero(v)]
        weights = {tuple(w.count(i) for i in range(3)) for w in words}
        assert len(weights) == 1
        mu, = weights
        twice = sum(a*a - b*b + (2-2*i)*(a-b)
                    for i, (a, b) in enumerate(zip(shape, mu)))
        total = np.zeros_like(v)
        for i, j in pairs:
            up = units[i, j] @ v
            if np.any(up):
                assert twice >= 2
                check(up)
                total += units[j, i] @ up
        assert np.array_equal(2*total, twice*v)
        if mu == shape:
            assert twice == 0 and np.array_equal(v, v[1]*top)

    check(top)
    for v in (first, second, 3*first - 7*second):
        check(v)
    print("Integer Casimir recursion passed on a two-dimensional weight space")


def swap_transpose(r):
    # Only test the swap identity. This small Weyl system does not test
    # the characteristic-eleven field construction or its all-length estimate.
    def adj(a):
        return a.conj().T

    def gamma(a):
        return a.reshape([r]*8).transpose(0, 1, 6, 7, 4, 5, 2, 3).reshape(a.shape)

    def close(a, b):
        np.testing.assert_allclose(a, b, rtol=0, atol=3e-12)

    q = r*r
    unit = np.eye(r)
    identity = np.eye(q*q)
    h = np.zeros_like(identity, dtype=complex)
    ht = np.zeros_like(h)
    wrong = np.zeros_like(h)
    z = np.exp(2j*np.pi/r)
    for a, b in product(range(r), repeat=2):
        w = np.roll(unit, a, axis=0) * z**((b*(np.arange(r)+a*pow(2, -1, r))) % r)
        phase = z**((a*a*b + b**3) % r)
        # Build (U x U) S_13 by permuting its input indices.
        u = np.kron(w.conj(), w)
        h += phase/r * np.kron(u, u).reshape([r]*8).swapaxes(4, 6).reshape(h.shape)
        # Build the proposed result independently in order 13,24.
        left = w.conj().ravel()/np.sqrt(r)
        right = w.T.ravel()/np.sqrt(r)
        block = np.kron(w, w.T)
        ht += phase * np.kron(np.outer(left, right.conj()), block)
        wrong += phase * np.kron(np.outer(left, left.conj()), block)
    expected = gamma(h).reshape([r]*8).transpose(0, 2, 1, 3, 4, 6, 5, 7).reshape(h.shape)
    close(ht, expected)
    assert np.max(abs(wrong-expected)) > 1e-3
    close(h, adj(h))
    close(adjoint_product := adj(ht) @ ht, identity)
    close(np.trace(h.reshape([q]*4), axis1=1, axis2=3), np.eye(q))
    close(np.trace(h.reshape([q]*4), axis1=0, axis2=2), np.eye(q))
    close(np.vdot(h, h), q*q)
    print(f"r={r} swap and both traces passed, unitarity error "
          f"{np.max(abs(adjoint_product-identity)):.2g}, wrong bra rejected")


if __name__ == "__main__":
    sixth_difference_constants()
    lowering_recursion()
    for prime in (3, 5):
        swap_transpose(prime)
