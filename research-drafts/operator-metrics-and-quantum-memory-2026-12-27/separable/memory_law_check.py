"""Finite diagnostics for Memory-Law.md. All asymptotic bounds are analytic."""
from itertools import product
from math import cosh, exp, log, pi, sqrt
import numpy as np


def spectral_grams():
    count = 0
    for n, a, beta in product((2, 4, 8, 16), (.01, .05, .12, .26), (0, .5)):
        b = n*a
        j = np.arange(n)
        h = int(44/a)+2
        k = np.arange(-h, h+1)
        x = 2*a*(k+beta)
        weights = 1/np.cosh(x/2)
        weights /= weights.sum()
        weights *= np.exp(-x*x/(1+b))
        observed = np.exp(1j*pi*np.outer(j, x)/b)
        gram = (observed*weights) @ observed.conj().T
        basis = np.exp(2j*pi*np.outer(j, j+beta)/n)/sqrt(n)
        eig = n*np.bincount(k % n, weights=weights, minlength=n)
        predicted = (basis*eig) @ basis.conj().T
        assert np.max(np.abs(predicted-gram)) < 2e-12
        assert np.max(np.abs(gram.imag)) < 2e-12 and eig.min() > 0
        inv = (basis*eig**(-0.5)) @ basis.conj().T
        assert np.max(np.abs(inv @ gram @ inv-np.eye(n))) < 2e-9
        count += 1
    return count


def word_average(n):
    length = 1 << n
    signed = []
    for i in range(n):
        u = np.zeros((length, length), dtype=np.int64)
        for s in range(length):
            u[s ^ (1 << i), s] = (-1)**((s % (1 << i)).bit_count())
        for v in signed:
            assert not np.any(u@v+v@u)
        assert np.array_equal(u@u, np.eye(length))
        signed.append(u)
    # Exact group sum by repeated two-term averages without normalizing.
    rng = np.random.default_rng(589+n)
    y = rng.integers(-4, 5, size=(5, length))
    g = y.T @ y
    for u in signed:
        g += u @ g @ u
    for u in signed:
        assert np.array_equal(u@g, g@u)
    spectrum = np.linalg.eigvalsh(g).reshape(-1, 1 << (n//2))
    assert np.max(np.ptp(spectrum, axis=1)) < 1e-8


def occupations():
    count = 0
    for a, beta, alpha in product((.1, .4, 1, 4), (0, .5), (.15, .4, .75)):
        q = [1/(1+exp(2*a*(j+beta))) for j in range(10)]
        p = np.array([1.])
        for v in q:
            p = np.r_[p*v, p*(1-v)]
        moment = np.sum(p**alpha)
        expected = sum(log(1+exp(-2*a*alpha*(j+beta))) -
                       alpha*log(1+exp(-2*a*(j+beta))) for j in range(10))
        assert abs(log(moment)-expected) < 1e-12
        for eta in (.03, .001, 1e-6):
            keep = p >= (eta/moment)**(1/(1-alpha))
            assert p[~keep].sum() <= eta
            assert log(keep.sum()) <= (log(moment)-alpha*log(eta))/(1-alpha)+1e-14
            count += 1
    return count


def crossing():
    def point(z, sign):
        a1 = sum(sign**k/cosh(k*z) for k in range(1, 8))
        a2 = sum(sign**k*k*z/np.sinh(k*z) for k in range(1, 8))
        return 4/pi*(a2-a1)/(1+2*a1)

    def bias(z):
        s = sum(1/cosh(k*z) for k in (1, 3, 5, 7))
        t = sum(1/cosh(k*z) for k in (2, 4, 6))
        return (8*s*(1+2*t)/(1+2*t+2*s)**2)**.125

    for z in (28, 44, 62, 80):
        q = z-16
        lo, hi = point(q, -1), point(q, 1)
        assert lo < point(z, -1) < 0 < point(z, 1) < hi
        assert hi/(hi-lo) > 1/3 and bias(z) < bias(q)/3


if __name__ == "__main__":
    print(spectral_grams(), "shifted Fourier and inverse square root checks")
    for n in (2, 4, 6):
        word_average(n)
    print("3 integer Clifford averages and", occupations(), "occupation truncations")
    crossing()
    print("4 biased interpolation checks")
