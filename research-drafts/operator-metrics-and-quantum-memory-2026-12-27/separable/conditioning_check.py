"""Finite checks of the conditional-testing proof and its entangled example."""
from fractions import Fraction as F
from itertools import product
import numpy as np


def penalty():
    # g(t) = (t+t^2)/2, m=c=2.
    m, c, lam = 2, 2, F(7, 3)

    def value(k, s):
        t = min(F(1), max(F(0), (s-k)/(2*(lam+k))))
        return t*(s-k)-(lam+k)*t*t, t

    count = 0
    for k in range(1, 13):
        for u in range(-8, 61):
            s = F(u, 2)
            f, t = value(k, s)
            for z in range(1+c*m):
                fnew, _ = value(k-1, s-z)
                assert fnew <= f-z*t+t+t*t+(m*c)**2/(4*lam)
                count += 1
    return count


def qubit_check():
    phi = np.array([1, 0, 0, 1])/np.sqrt(2)
    rho = (np.outer(phi, phi)+np.eye(4)/4)/2
    r = rho.reshape(2, 2, 2, 2)
    pt = r.transpose(0, 3, 2, 1).reshape(4, 4)
    assert np.allclose(np.linalg.eigvalsh(pt), [-1/8, 3/8, 3/8, 3/8])
    gen = np.random.default_rng(2709)
    for _ in range(64):
        x = gen.normal(size=(2, 2))+1j*gen.normal(size=(2, 2))
        p = x.conj().T @ x
        p /= np.trace(p)
        marginal = np.einsum('abcd,db->ac', r, p)
        assert np.allclose(2*marginal, p.T/2+np.eye(2)/4)
        assert np.linalg.eigvalsh(2*marginal).max() <= 0.75+1e-12
    q = np.array([0.9, 0.1])
    p = np.array([0.75, 0.25])
    for t in (0.125, 0.25, 0.5, 0.75, 0.875):
        alpha = 1/(1-t)
        weights = p*q**(-t)
        norm = np.linalg.norm(weights, alpha)
        dual = (weights/norm)**(alpha-1)
        assert abs(np.linalg.norm(dual, 1/t)-1) < 1e-12
        witness = dual*q**(-t)
        assert np.allclose(p@witness, norm)
        assert np.diag(rho) @ np.kron(witness, witness) >= norm**2-1e-10


def policy():
    # Path accounting for independent uniform bit pairs under comparison.
    for n in range(1, 7):
        target = n+1
        total = F(0)
        for path in product(range(4), repeat=n):
            budget = F(1)
            s = target
            for j, x in enumerate(path):
                z = x.bit_count() if (s+j) % 2 else int(x == 0)*2
                s -= z
                budget *= F(1, 2**z)
            assert budget >= F(1, 4**n)
            accept = F(1, 4**n*2**max(s, 0))
            assert budget*accept <= F(1, 2**target*4**n)
            total += F(1, 4**n)*accept
        assert total <= F(1, 2**target)


if __name__ == "__main__":
    print(penalty(), "rational potential comparisons")
    qubit_check()
    policy()
    print("64 conditioned states, 5 tensor witnesses and 6 binary-pair policies")
