"""Finite algebra checks for Shifted-Response.md, independent of the estimates."""
from itertools import permutations
from math import prod

import numpy as np


def same(x, y):
    np.testing.assert_allclose(x, y, atol=5e-12, rtol=5e-12)


def check(n, a, rng):
    size = 1 << n
    eye = np.eye(size)
    parity = np.array([(-1)**k.bit_count() for k in range(size)])
    v = a * (1 + 2 * np.arange(n))
    r = np.exp(-v/2)
    d = np.tanh(v/2)
    p = r**2/(1+r**2)
    prob = np.array([prod(p[j] if k >> j & 1 else 1-p[j]
                          for j in range(n)) for k in range(size)])
    root = np.diag(np.sqrt(prob))
    c = np.zeros((n, size, size))
    for j in range(n):
        for k in range(size):
            if k >> j & 1:
                c[j, k ^ (1 << j), k] = (-1)**(k % (1 << j)).bit_count()
        same(c[j] @ root, r[j]*root @ c[j])

    def signed(q):
        return (parity*prob) @ np.diag(q)

    # Include a spectator sign of non-unit expectation in all actual traces.
    sign = -.43
    tm = [sign*signed(eye)]
    q = eye
    for j, t in enumerate(c):
        q = q @ (eye - 2*t.T @ t)
        tm.append(sign*signed(q))
        same(tm[-2], d[j]*tm[-1])
    same(tm[-1], sign)

    # Rational clipping and the ordered finite-defect identities.
    word = np.diag(parity)
    for j, t in enumerate(c):
        err = rng.normal(size=t.shape) + 1j*rng.normal(size=t.shape)
        t = t + .015*err*(parity[:, None] != parity)
        h = t.conj().T @ t
        defect = h + t @ t.conj().T - eye
        z = t @ t
        inv = np.linalg.inv(eye+h)
        occ = 4*h @ inv @ inv
        same(h @ h - h, t.conj().T @ defect @ t - z.conj().T @ z)
        same(h-occ, (h+3*eye) @ inv @ inv @ (h @ h-h))
        vword = np.diag(parity) @ word
        same(t @ word, -word @ t - np.diag(parity) @ (t @ vword-vword @ t))
        word = word @ (eye-2*occ)
        assert np.linalg.norm(word, 2) <= 1+1e-12

    # Real orthogonal mixing of the even filters. The odd partners need
    # not be orthogonal. Truncate every factor to exactly the first m sites.
    g, _ = np.linalg.qr(rng.normal(size=(n, n)))
    rad = np.linalg.norm(g*d, axis=1)
    pairs = []
    for m in range(n+1):
        b = np.einsum("ij,jkl->ikl", g[:, :m], c[:m]+c[:m].transpose(0, 2, 1))
        skew = np.einsum("ij,jkl->ikl", (g*d/rad[:, None])[:, :m],
                         c[:m]-c[:m].transpose(0, 2, 1))
        pairs.append(skew @ b)
    for j in range(n):
        same(prob[:, None]*b[j]-b[j]*prob,
             rad[j]*(prob[:, None]*skew[j]+skew[j]*prob))
        for order in permutations(range(j)):
            q = eye
            for i in order:
                q = q @ pairs[n][i]
            same(signed(q), rad[j]/2*signed(pairs[n][j] @ q + q @ pairs[n][j]))

    for order in permutations(range(n)):
        previous = np.zeros_like(eye)
        total = 0.
        for m, block in enumerate(pairs):
            q = eye
            for i in order:
                q = q @ block[i]
            diff = q-previous
            # Restrict to higher bits all zero and use only prefix weights.
            cut = 1 << m
            prefix = prob[:cut]/sum(prob[:cut])
            total += tm[m]*((parity[:cut]*prefix) @ np.diag(diff)[:cut])
            previous = q
        same(total, sign*signed(previous))


if __name__ == "__main__":
    rng = np.random.default_rng(598311)
    for n in range(1, 5):
        for a in (.03, .4, 1., 3.):
            check(n, a, rng)
    print("Passed: clipping, parity recurrence, KMS insertion, prefix increments.")
