"""Integer checks of the sector selection and repeated Bell contractions.

All dense products use Python integers. Matrices representing complex
operators are expanded into real and imaginary parts where necessary.
"""
from itertools import permutations, product
from math import comb, factorial
import numpy as np


def permutation_matrix(words, perm):
    index = {v: i for i, v in enumerate(words)}
    u = np.zeros((len(words), len(words)), dtype=object)
    for j, v in enumerate(words):
        u[index[tuple(v[i] for i in perm)], j] = 1
    return u


def outer(u):
    return np.outer(u.ravel(), u.ravel())


def trace_one(x, d):
    return np.trace(x.reshape(d, d, d, d), axis1=1, axis2=3)


def verify_links(k):
    words = list(product(range(2), repeat=k))
    d = len(words)
    scale = factorial(k)
    ident = np.eye(d, dtype=object)
    group = [permutation_matrix(words, p) for p in permutations(range(k))]
    # link represents scale times F
    link = sum(outer(u) for u in group)
    assert np.array_equal(trace_one(link, d), scale * ident)
    # A positive, permutation-invariant, non-real probe, not normalized.
    idx = np.arange(d, dtype=object)
    a = (index_mix(idx, 1) - 3)
    b = (index_mix(idx, 2) - 3)
    real = ident + sum(u @ (outer(a) + outer(b)) @ u.T for u in group)
    imag = sum(u @ (np.outer(b, a) - np.outer(a, b)) @ u.T for u in group)
    assert np.any(imag) and (imag == -imag.T).all()
    probe = np.kron(real, real) + np.kron(imag, imag)
    total = sectors = 0
    for j in range(1 + k // 2):
        # For (k-j,j) the character is the difference between the
        # permutation characters of j-subsets and (j-1)-subsets.
        f = comb(k, j) - (comb(k, j-1) if j else 0)
        mult = k - 2*j + 1
        sign = [(sum(w) == j) - (sum(w) == j-1) for w in words]
        projector = f * sum(int(np.dot(sign, u.diagonal())) * u for u in group)
        assert np.array_equal(projector @ projector, scale * projector)
        assert projector.trace() == scale * mult * f
        # Each sector here represents scale**2 times F_lambda.
        sector = np.kron(projector, ident) @ link
        assert np.array_equal(sector, sector.T)
        assert np.array_equal(f * (sector @ sector), scale**2 * mult * sector)
        assert sector.trace() == scale**2 * mult * f
        assert np.array_equal(trace_one(sector, d), scale * projector)
        # tr(F_lambda (conj(eta) x eta)) = tr((P_lambda eta)^2)
        pr, pi = projector @ real, projector @ imag
        value = (sector * probe.T).sum()
        assert value == (pr @ pr - pi @ pi).trace()
        assert value * mult * f >= pr.trace()**2 > 0
        total += sector
        sectors += 1
    assert np.array_equal(total, scale * link)
    print("k =", k, "sectors =", sectors, "entries per sector =", d**4)
    return link


def index_mix(i, seed):
    return ((seed * i + i**2 + 3 * seed) % 7)


def append_pair(left, link, pair):
    # Old outgoing auxiliary a, new incoming b, new outgoing c.
    # After tracing a,b the remaining matrix has entries c,C.
    # This is a literal partial trace of a joint matrix product.
    d = len(left)
    whole = np.kron(link, np.eye(d, dtype=object)) @ np.kron(left, pair)
    return np.trace(whole.reshape(d*d, d, d*d, d), axis1=0, axis2=2)


def verify_chain(link):
    d = 4
    scale = 2  # 2! for k=2
    # One copy is unnormalized. Incoming marginal has rational norm
    # bounded by the largest absolute row sum.
    v = np.fromfunction(lambda i, j: (i*i + i*j + 3*j + 1) % 5 - 2,
                        (d*d, 5), dtype=int).astype(object)
    pair = v @ v.T
    inc = trace_one(pair, d)
    out = np.trace(pair.reshape(d, d, d, d), axis1=0, axis2=2)
    assert np.any(pair * pair.trace() != np.kron(inc, out))
    bound = scale * max(abs(inc).sum(axis=1))
    eta = inc
    exact = (link * np.kron(eta, eta).T).sum()
    independent = np.kron(eta, eta)
    current = out
    target = eta * eta.trace()
    for m in range(2, 8):
        current = append_pair(current, link, pair)
        assert 0 < current.trace() <= pair.trace() * bound**(m-1)
        target = append_pair(target, link, independent)
        assert np.array_equal(target, eta * eta.trace() * exact**(m-1))
    print("Chains through 7 pairs with correlated reference and product target")


if __name__ == "__main__":
    for n in range(1, 5):
        link_n = verify_links(n)
        if n == 2:
            verify_chain(link_n)
