"""Finite checks for Matching-Tests.md, including noncommuting spectra."""
from itertools import product
import numpy as np


def tensor(items):
    result = np.ones((1, 1))
    for x in items:
        result = np.kron(result, x)
    return result


def psd_power(x, alpha):
    eig, u = np.linalg.eigh(x)
    assert min(eig) > 0
    return (u * eig**alpha) @ u.conj().T


def matrix(rng):
    z = rng.normal(size=(2, 2)) + 1j*rng.normal(size=(2, 2))
    h = z @ z.conj().T + np.eye(2)/2
    return h / np.trace(h).real


def support_check(rng):
    sig = tensor(matrix(rng) for _ in range(2))
    x = sum(tensor(matrix(rng) for _ in range(2)) for _ in range(3))
    v = psd_power(sig, .25)
    b = v @ x @ v
    opt = np.linalg.norm(b)
    tau = v @ (b / opt) @ v
    vec = (v @ v).flatten()
    assert np.trace(tau).real <= 1 + 1e-12
    assert abs(np.trace(tau @ x) - opt) < 1e-12
    assert abs(vec.conj() @ np.kron(x, x.conj()) @ vec - opt**2) < 1e-12


def mixed_check(rng, m):
    rho = matrix(rng)
    a = matrix(rng)
    s = psd_power(a, .25)
    b = matrix(rng)
    tau = s @ b @ s / np.linalg.norm(b)
    assert np.linalg.norm(tau @ rho - rho @ tau) > 1e-8
    p, u = np.linalg.eigh(rho)
    q, v = np.linalg.eigh(tau)
    law = abs(v.conj().T @ u)**2 * p
    assert abs(law.sum() - 1) < 1e-12
    rate = np.sum(law*np.log(p[None, :] / q[:, None]))
    overlap = tensor([v.conj().T @ u] * m)
    words = np.array(list(product(range(2), repeat=m)))
    # Associate each word to the value for its type, with exact multiplicities.
    counts = words.sum(axis=1)
    pp = p[1]**counts * p[0]**(m-counts)
    qq = q[1]**counts * q[0]**(m-counts)
    joint = tensor([law] * m)
    full = overlap * np.sqrt(pp)
    test = tensor([matrix(rng) for _ in range(m)])
    for shift in (-.5, -.125, .125, .5):
        c = np.exp(m*(rate+shift))
        keep = pp[None, :] <= c*qq[:, None]
        small = full * keep
        tail = joint[~keep].sum()
        assert abs(np.linalg.norm(full - small)**2 - tail) < 1e-12
        assert np.linalg.norm(small / np.sqrt(qq[:, None]), 2)**2 <= (m+1)*c+1e-11
        accept = np.trace(test @ full @ full.conj().T).real
        cost = np.dot(qq, np.diag(test).real)
        assert np.sqrt(accept) <= np.sqrt((m+1)*c*cost)+np.sqrt(tail)+1e-12


if __name__ == "__main__":
    rng = np.random.default_rng(30528)
    for _ in range(16):
        support_check(rng)
        for m in range(1, 6):
            mixed_check(rng, m)
    print("16 support identities and 320 noncommuting spectral splits passed")
