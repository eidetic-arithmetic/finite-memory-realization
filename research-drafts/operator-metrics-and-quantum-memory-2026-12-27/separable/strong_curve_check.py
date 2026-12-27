"""Finite diagnostics for Strong-Curve.md. The proof uses power bounds for all n."""
from fractions import Fraction as F
from math import comb
import numpy as np


def weight(m, j, k):
    return 2**(k*max(6*m, 8*j))


def flags():
    count = 0
    for k in (1, 2, 3, 8):
        for n in range(1, 17):
            for j in range(n+1):
                for a in range(j+1):
                    for b in range(n-j+1):
                        sub = weight(a+b, a, k)
                        rest = weight(n-a-b, j-a, k)
                        assert sub <= weight(n, j, k) <= sub*rest
                        count += 1
            for u in (range(1, 9) if n % 4 == 0 else ()):  # exact powers u/8
                moment = sum(comb(n, j) * 2**(u*k*max(6*n, 8*j)//8)
                             for j in range(n+1))
                x = 2**(u*k*6*n//8 + n)
                y = (1+2**(u*k))**n
                assert max(x, y) <= moment <= x+y
            if n % 8 == 0:
                rate = 2**(6*k*n+n//8)
                prob = sum(comb(n, j) * min(F(1), F(weight(n, j, k), rate))
                           for j in range(n+1))/2**n
                rare = F(sum(comb(n, j) for j in range(3*n//4+1, n+1)), 2**n)
                assert F(1, 2**(n//8)) <= prob <= F(1, 2**(n//8))+rare
    return count


def fixed_law():
    # Exact log weights of the first three hinges and of fixed-prefix laws.
    c = (F(1, 4), F(1, 4**4), F(1, 4**16))
    for u in c:
        x = u**2
        assert 2*u**4*x == 2*x**3
        assert x**2 < u*x
    def hinge(m, j):
        return m + sum(u*max(0, j-(F(1, 2)+u*u)*m) for u in c)

    def prefix(m, j, n, eps):
        return max(2*min(m, n), (1-eps**2)*m+max(0, j-(F(1, 2)+eps)*m))

    count = 0
    for n in (0, 1, 3, 7):
        for eps in (F(1, 16), F(1, 64)):
            scores = {}
            for m in range(13):
                for j in range(m+1):
                    score = prefix(m, j, n, eps) if n else hinge(m, j)
                    assert 0 <= score <= 2*m
                    if n and m <= n:
                        assert score == 2*m
                    scores[m, j] = score
                    for a in range(j+1):
                        for b in range(m-j+1):
                            s = scores[a+b, a]
                            assert s <= score <= s+scores[m-a-b, j-a]
                            count += 1
    return count


def power(x, s):
    w, v = np.linalg.eigh(x)
    assert w.min() > 0
    return (v * w**s) @ v.conj().T


def block(rng, n):
    def sample():
        a = rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))
        b = np.eye(n)/2 + a @ a.conj().T
        return b / np.trace(b).real
    rho, tau, x = sample(), sample(), sample()
    assert np.linalg.norm(rho @ tau - tau @ rho) > 1.e-8
    w, v = np.linalg.eigh(tau)
    levels = np.ceil(np.log2(w))
    rounded = 2.**levels
    a = v.conj().T @ rho @ v
    pinched = a*(levels[:, None] == levels[None, :])
    m = len(set(levels))
    assert min(np.linalg.eigvalsh(m*pinched-a)) >= -1.e-10
    x = x / np.trace(tau @ x).real
    for t in (.1, .25, .5, .75, .9):
        alpha = 1/(1-t)
        def norm(b, weights):
            y = weights**(-t/2)
            ev = np.linalg.eigvalsh(y[:, None] * b * y[None, :])
            return np.linalg.norm(ev, alpha)
        value = norm(a, w)
        assert np.trace(rho @ power(x, t)).real <= value+1.e-9
        assert value <= m*2**t*norm(pinched, rounded)+1.e-9


if __name__ == "__main__":
    print(flags(), "subset and split checks")
    print(fixed_law(), "fixed-law and common-prefix comparisons")
    rng = np.random.default_rng(6025)
    for n in range(2, 10):
        for _ in range(12):
            block(rng, n)
    print("480 noncommuting spectral comparisons")
