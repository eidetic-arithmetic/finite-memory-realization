"""Checks for concentration.tex. Requires NumPy."""
from fractions import Fraction as F
from itertools import product
from math import sqrt
import numpy as np


def scalar(q, x, y):
    # x=e^u, y=e^(v-u). Use r / sqrt(q-1) to stay rational.
    r = F(x-1, x+q-1)
    s = F(y-1, y+q-1)
    z = s/r
    assert z >= 1
    b = F(q-2, q)
    slope = 2*b + ((1+1/z)/r - (q-1)*(1+z)*r)/q
    dlogr = x*F(q, (x-1)*(x+q-1))
    dlogs = y*F(q, (y-1)*(y+q-1))
    assert slope == dlogr+dlogs > 0
    xi = (q-1)*z*r*r/(1+(q-1)*z*r*r)
    # g=2 log f0 + log(1+z*r_actual^2).
    dg = 2*(q-1)*r/q + 2*xi*dlogr
    assert dg == 2*b*xi+2*(q-1)*(z+1)*r/(q*(1+(q-1)*z*r*r))
    # f0(u)^2 + f1(u)^2 = f0(2u) after removing a common exponential.
    assert (x+q-1)**2 + (q-1)*(x-1)**2 == q*(x*x+q-1)


def transitions(n, k, q, u, z):
    rng = np.random.default_rng(49+q+13*n)
    d = 4
    operators = []
    for _ in range(6):
        basis = np.linalg.qr(rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d)))[0]
        for j in range(d):
            v = basis[:, j]
            E = np.outer(v, v.conj())/6
            I = tuple(sorted(rng.choice(n, size=k, replace=False)))
            labels = rng.integers(q, size=n)
            operators.append((E, I, labels))
    assert np.allclose(sum(E for E, _, _ in operators), np.eye(d))
    assert np.linalg.norm(operators[0][0] @ operators[-1][0] -
                          operators[-1][0] @ operators[0][0]) > 1e-6
    H = np.empty((q,)*n + (d, d), complex)
    Fmat, dF = np.empty_like(H), np.empty_like(H)
    chars = list(product(range(q), repeat=n))
    for x in chars:
        H[x] = sum(E*(sum(x[i] == y[i] for i in I) - k/q)
                   for E, I, y in operators)
        val, vec = np.linalg.eigh(H[x])
        Fmat[x] = (vec*np.exp(u*val)) @ vec.conj().T
        dF[x] = H[x] @ Fmat[x]
    fft = lambda t: np.fft.fftn(t, axes=tuple(range(n)), norm="forward")
    Fhat, dFhat = fft(Fmat), fft(dF)
    norm = sum(z**np.count_nonzero(s)*np.linalg.norm(Fhat[s])**2 for s in chars)
    du = 2*sum(z**np.count_nonzero(s)*np.vdot(Fhat[s], dFhat[s]).real
               for s in chars)/norm
    A, B = {}, {}
    total = mean = 0
    for s in chars:
        S = sum(1 << i for i in range(n) if s[i])
        D = Fhat[s]*sqrt(z**S.bit_count()/norm)
        for E, I, _ in operators:
            mass = np.vdot(D, E @ D).real
            assert mass >= -1e-12
            mass = max(mass, 0)
            total += mass
            mean += mass*S.bit_count()
            for i in I:
                bag = B if s[i] else A
                key = (S & ~(1 << i), i)
                bag[key] = bag.get(key, 0)+mass
    assert abs(total-1) < 1e-10
    overlap = sum(B.values())
    assert overlap <= mean+1e-10
    c = sum(sqrt(a*B[key]) for key, a in A.items())
    estimate = 2*(q-2)/q*overlap+2*sqrt(q-1)/q*(sqrt(z)+1/sqrt(z))*c
    assert du <= estimate + 1e-10
    assert c*c <= overlap*(k-overlap)+1e-10
    assert np.log(d)-1e-10 <= np.log(norm) <= np.log(d)+2*u*k*sqrt(z)+1e-10


if __name__ == "__main__":
    count = 0
    for q in range(2, 31):
        for x in range(2, 16):
            for y in range(x, 17):
                scalar(q, F(x), F(y))
                count += 1
    print("Exact rational path identities:", count)
    for q, u, z in product((2, 3, 4, 5), (0.01, 0.3, 2), (1, 1.2, 3)):
        transitions(3, 2, q, u, z)
    print("Numerical Fourier bounds on 36 noncommuting examples.")
