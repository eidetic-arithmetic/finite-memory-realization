"""Checks for Entropy-Transition.md. Python 3 with NumPy."""
import numpy as np
from math import sqrt
from fractions import Fraction as F


def paired_packets(m, batch):
    # Unweighted stage of the two orthonormal transforms and joint localization.
    j = np.arange(1, m)[:, None]
    k = np.arange(1, m+1)[None, :]
    theta = np.pi*j/m
    c = np.cos((k-.5)*theta)*np.sqrt(2/m)
    s = np.sin((k-.5)*theta)*np.sqrt(2/m)
    assert np.allclose(c @ c.T, np.eye(m-1))
    assert np.allclose(s @ s.T, np.eye(m-1))
    y = np.linspace(-np.pi, np.pi, 24*m, endpoint=False)[None, :]
    freq = batch*m+k.T
    q = np.sqrt(2)*(c @ np.cos(freq*y)+s @ np.sin(freq*y))
    assert np.allclose((q*q).mean(axis=1), 2)
    angle = y-theta
    direct = np.zeros_like(q)
    for t in range(1, m+1):
        direct += np.cos(batch*m*y+t*angle+theta/2)
    assert np.allclose(q, (2/np.sqrt(m))*direct)
    return ((1-np.cos(angle))*q*q).mean(axis=1).max()


def order_check(rng, r, eta):
    # Perturb a product bit by a coherent block. Verify (10) and (11)
    # with directly computed positive errors, including noncommuting blocks.
    n = 4
    a = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
    a = a @ a.conj().T
    a /= a.trace()
    gamma = np.diag([1, r*r])/(1+r*r)
    v = rng.normal(size=2*n)+1j*rng.normal(size=2*n)
    rho = (1-eta)*np.kron(gamma, a)+eta*np.outer(v, v.conj())/np.vdot(v, v)
    x, y = rho[:n, :n], rho[n:, n:]
    target = np.kron(gamma, x+y)

    def pos(t):
        ev, u = np.linalg.eigh(t)
        return (u*np.maximum(ev, 0)) @ u.conj().T

    def diag_error(t):
        e = pos(t)
        return 2*(e[:n, :n]+e[n:, n:])

    id0 = np.diag([1., 0.])
    id1 = np.eye(2)-id0
    e = diag_error(np.kron(id0, y)-(r*r+eta)*rho)
    f = diag_error(np.kron(id1, x)-(r**-2+eta)*rho)
    zeta = 20*sqrt(eta)/min(r*r, 1)
    err = np.kron(np.eye(2), 20*(e+f)/(min(r*r, 1)*sqrt(eta)))
    for sign in (-1, 1):
        assert np.linalg.eigvalsh(err+zeta*target+sign*(rho-target)).min() > -1e-10


def rates():
    # All endpoint margins and changes of branch are checked over the rationals.
    for b in (F(2), F(5, 2), F(7), F(18)):
        for alpha in (F(1, 100), F(1, 20), F(1, 5)):
            n = int(8*b/alpha)
            sigma = alpha/100
            for i in range(1, n+1):
                e = (1-alpha/2)*b-2*(1-alpha)*i/n
                assert e >= alpha+2*(1-alpha)*(1-F(i, n))
                assert e > 5*sigma+(1-alpha)*b*(1-F(i-1, n))
    for t in (7, 8, 12, 20):
        b = F(t*t, 24)
        order = F(1, 1+t)
        rank = F(1+t, 12)
        assert rank-order*b/(1-order) == (1+1/order)/24
        for lam in (order/4, order/2, order):
            power = (1-lam/order)*rank+lam/order*(1/order-order)/24
            assert power/(1-lam) == rank-lam*b/(1-lam)
        lam = F(t, t-1)
        d = (1-1/lam)**2/24
        assert ((1-1/lam**2)/24-d)/(1-1/lam) == 1/(12*lam)


if __name__ == '__main__':
    for batch in (0, 1, 4):
        leaks = [paired_packets(m, batch) for m in (8, 16, 32, 64)]
        assert max(np.diff(leaks)) < 0
    rng = np.random.default_rng(27122026)
    for r in (.2, .5, .96):
        for eta in (1e-10, 1e-8, 1e-6):
            for trial in range(8):
                order_check(rng, r, eta)
    rates()
    print("12 window pairs of transforms, 72 order tests and all rational margins passed")
