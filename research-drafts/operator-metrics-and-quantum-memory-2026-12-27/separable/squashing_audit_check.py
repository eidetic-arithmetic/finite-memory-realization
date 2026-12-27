"""Independent finite diagnostics for squashing-audit.tex (Python, NumPy, SciPy).
All matrix comparisons are floating point. No finite case proves a limit.
"""
from itertools import product
from math import exp, log, pi
import numpy as np
from numpy.linalg import eigvalsh
from scipy.integrate import quad

rng = np.random.default_rng(617031)


def near(a, b, tol=1e-9):
    np.testing.assert_allclose(a, b, rtol=tol, atol=tol)


def entropy(r):
    p = eigvalsh(r)
    assert min(p) > -1e-10
    p = p[p > 1e-14]
    return -p @ np.log(p)


def psi(weights, params):
    # Use log1p and a difference from 1 to avoid subtraction near y=0.
    c2 = 1 - params**2

    def f(y):
        return np.log1p(y*y * (weights @ (c2/(1-y*y*c2))))/(2*y*y)

    return quad(f, 0, 1, epsabs=2e-11, epsrel=2e-11, limit=200)[0]


def stress_reflections():
    gaps = []
    for n, power, singular in product([3, 5, 9], [1., 4.], [False, True]):
        u = np.linalg.qr(rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n)))[0]
        v = (u * (-1.)**np.arange(n)) @ u.conj().T
        p = np.exp(-power*np.arange(n)*3/n)
        if singular:
            p[-1] = 0.
        p /= p.sum()
        r = np.diag(p)
        total = p[:, None] + p[None, :]
        keep = total > 0
        weights = (total * abs(v)**2 / 2)[keep]
        s = 2*np.sqrt(np.outer(p, p)[keep])/total[keep]
        near(weights.sum(), 1)
        bound = psi(weights, s)
        gain = entropy((r+v@r@v)/2) - entropy(r)
        assert -1e-10 < gain <= bound + 1e-9
        assert bound <= log(2)/2 - pi/4*(weights@s - 2/pi) + 1e-9
        gaps.append(bound-gain)
    print("Complex and singular reflection cases", len(gaps), "least slack", min(gaps))


def modes(energies):
    n = len(energies)
    bits = np.array(list(product([0, 1], repeat=n)))
    p = np.exp(-bits@energies)
    p /= p.sum()
    sign = (-1.)**bits.sum(axis=1)
    flips = []
    for j in range(n):
        f = np.zeros((len(p), len(p)))
        cols = np.arange(len(p))
        f[cols ^ (1 << (n-1-j)), cols] = (-1.)**bits[:, :j].sum(axis=1)
        flips.append(f)
    return p, sign, flips


def split(p, sign, v):
    # Transport odd density to even space, without sorting the eigenbasis.
    even = sign == 1
    u = v[np.ix_(even, ~even)]
    near(u@u.T, np.eye(len(u)))
    mem = np.diag(p[even]) + (u*p[~even])@u.T
    doubled = (np.diag(p)+(v*p)@v.T)/2
    near(eigvalsh(doubled), np.repeat(eigvalsh(mem)/2, 2))
    return mem


def parity_cases():
    cases = 0
    for beta, a in product([0., .5], [.22, .65, 1.1]):
        energies = 2*a*(np.arange(4) + beta)
        p, sign, flips = modes(energies)
        s = 1/np.cosh(energies/2)
        weights = np.where(energies > 0, 2*s, s)
        weights /= weights.sum()
        v = np.einsum("i,ijk->jk", np.sqrt(weights), flips)
        near(v@v, np.eye(len(v)))
        law_gain = psi(weights, s)
        near(entropy((np.diag(p)+(v*p)@v.T)/2)-entropy(np.diag(p)), law_gain)
        x = np.log(p[:, None]/p[None, :])
        for j, w in enumerate(energies):
            if not w:
                continue
            b = v * (abs(abs(x)-w) < 1e-10) / np.sqrt(weights[j])
            d = 1j*np.sign(x)*b
            near(b, flips[j])
            near(-1j*d@b, np.diag(1-2*np.array(list(product([0, 1], repeat=4)))[:, j]))
            near((p[:, None]-p[None, :])*b +
                 1j*np.tanh(w/2)*(p[:, None]+p[None, :])*d, 0)
        for ratio in [0., .36, 1.]:
            # A multiplicity space splits each sign mass unequally.
            q = np.array([(1+ratio)/2, (1-ratio)/2])
            if beta == .5:
                canonical = split(np.kron(p, q), np.kron(sign, [1., -1.]),
                                  np.kron(v, np.eye(2)))
                cost = entropy(np.diag(np.kron(p, q))) - entropy(canonical)
            else:
                canonical = split(p, sign, v)
                cost = entropy(np.diag(p)) - entropy(canonical)
            near(cost, log(2)-law_gain)
            tail = np.array([.33*q[0], .67*q[0], .23*q[1], .77*q[1]])
            spectator = split(np.kron(p, tail), np.kron(sign, [1., 1., -1., -1.]),
                              np.kron(v, np.eye(4)))
            upper = np.pad(eigvalsh(canonical)[::-1], (0, len(spectator)-len(canonical)))
            lower = eigvalsh(spectator)[::-1]
            assert max(np.cumsum(lower-upper)) < 1e-9
            cases += 1
    print("Parity and all partial-sum comparisons", cases)


def shell_cases():
    cases = 0
    for a, beta in product([.002, .015, .1, .37, 1., 1.2, 3.], [0., .5]):
        h, step = 10., 8
        j_count = min(6, max(1, int(pi/(4*h*a)))) if a <= 1 else 1
        centers = [r*step if a <= 1 else 2*a*(r*step+beta) for r in range(1, 4)]
        m = int((max(centers)+40)/(2*a))+1
        x = 2*a*(np.arange(-m, m+1)+beta)
        w = 1/np.cosh(x/2)
        z = w.sum()
        w /= z
        windows = []
        for u in centers:
            g = np.exp(u/4)*(np.exp(-(x-u)**2/2)+np.exp(-(x+u)**2/2))
            for j in range(j_count):
                windows.append(g*np.exp(1j*j*h*x)*(np.sqrt(z) if a > 1 else 1.))
        g = np.array(windows)
        gram = (g*w)@g.conj().T
        near(gram.imag, 0)
        diag = np.diag(gram).real
        assert min(diag) > .1
        assert max(abs(gram-np.diag(diag)).sum(axis=1)) < min(diag)/2
        cases += 1
    print("Gaussian window Gram tests", cases)


def moving_window():
    # Integrate the time kernel directly, using a sinc factor for the
    # transform of the uniform convolution. Include sites closer than 1.
    k = 6
    def ker(u):
        return np.sinc(u/(2*k*pi))**(2*k)
    def ft(x):
        return quad(ker, 0, 160, weight="cos", wvar=x, epsabs=1e-11)[0]
    z = ft(0.)
    near(ft(1.25)/z, 0)
    count = 0
    for a, beta in product([.04, .21, .6, 1.2], [0., .5]):
        sites = 2*a*(np.arange(-8, 9)+beta)
        m = np.arange(-16, 17)
        values = np.array([ft(2*a*l)/z for l in m]) * np.sinc(m)
        indices = np.rint((sites[:, None]-sites[None, :])/(2*a)).astype(int)
        near(values[indices+16], np.eye(len(sites)))
        count += 1
    print("Moving lattice transform tests", count)


if __name__ == "__main__":
    stress_reflections()
    parity_cases()
    shell_cases()
    moving_window()
