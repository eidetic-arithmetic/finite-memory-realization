"""Finite exact checks accompanying spin-cuts.tex. Requires SymPy."""
from itertools import product
from math import comb

from sympy import (I, Matrix, Rational as Q, binomial, diag, eye,
                   kronecker_product, simplify, sqrt, zeros)


def spectrum(a):
    """Characteristic polynomial with zero roots removed."""
    coeff = a.expand().charpoly().all_coeffs()
    while not coeff[-1]:
        coeff.pop()
    return coeff


def cut_spectra(d, n):
    # Unnormalized integer pure state. All matrices below have the same trace.
    labels = list(product(range(d), repeat=n))
    amp = [((k*k+3*k+9) % 13)-6 + I*((k*7 % 11)-5)
           for k in range(d**n)]
    omega = {2: -1, 3: (-1+I*sqrt(3))/2}[d]
    A = [Matrix(d**j, d**(n-j), amp) for j in range(n+1)]
    for x in A:
        assert spectrum(x*x.H) == spectrum(x.H*x)
    count = 0
    for j in range(1, n):
        x = A[j]
        # Dephasing at either boundary spin. Off-diagonals disappear by
        # averaging the phases inserted on a bond.
        for y, read in [(x, lambda a: a % d),
                        (x.T, lambda a: a // d**(n-j-1))]:
            rho = (y*y.H).expand()
            z = diag(*[omega**read(a) for a in range(y.rows)])
            twirl = sum((z**a*rho*(z.H)**a for a in range(d)),
                        zeros(y.rows)).expand()/d
            twirl = twirl.applyfunc(simplify)
            blocks = []
            for s in range(d):
                sub = y[[a for a in range(y.rows) if read(a) == s], :]
                blocks.append(sub.H*sub)
            assert spectrum(twirl) == spectrum(diag(*blocks))
            count += 1
        # Gram matrix of the actual bond purification.
        phases = Matrix([[omega**((s*(x[j-1]-x[j])) % d)
                          for x in labels] for s in range(d)])
        prob = [simplify(a*a.conjugate()) for a in amp]
        gram = (phases*diag(*prob)*phases.H).expand()
        assert all(simplify(gram[a, b] - gram[(a-b) % d, 0]) == 0
                   for a, b in product(range(d), repeat=2))
    print(f"d={d}, n={n}: {count} boundary spectra and {n-1} phase laws")


def pauli_checks():
    X = Matrix([[0, 1], [1, 0]])
    Y = Matrix([[0, -I], [I, 0]])
    Z = diag(1, -1)
    n = 4

    def local(a, j):
        return kronecker_product(*[a if k == j else eye(2)
                                   for k in range(n)])

    xs, zs = [[local(a, j) for j in range(n)] for a in [X, Z]]
    c = []
    prefix = eye(2**n)
    for j in range(n):
        c.extend([prefix*zs[j], prefix*local(Y, j)])
        assert I*c[2*j]*c[2*j+1] == xs[j]
        if j:
            assert I*c[2*j-1]*c[2*j] == zs[j-1]*zs[j]
        prefix = prefix*xs[j]
    assert all(c[i]*c[j]+c[j]*c[i] == 2*int(i == j)*eye(2**n)
               for i, j in product(range(2*n), repeat=2))
    # An explicit moment comparison for several nontrivial Gaussian states.
    for shift in range(1, 4):
        vec = Matrix([shift+i*i for i in range(n)])
        u = eye(n)-2*vec*vec.T/vec.dot(vec)
        pairs = [I*c[2*j]*sum((u[j, k]*c[2*k+1] for k in range(n)),
                               zeros(2**n)) for j in range(n)]
        state = eye(2**n)
        for j, pair in enumerate(pairs):
            state = state*(eye(2**n)+Q(j+2, n+2)*pair)/2
        assert state.trace() == 1
        for width in range(1, n):
            cov = Matrix(width, width, lambda j, k:
                         (state*I*c[2*j+1]*c[2*k+2]).trace())
            assert cov.det() == (state*zs[0]*zs[width]).trace()
    print("Majorana generators, field and bond signs, 9 Wick determinants")


def elliptic_coefficients():
    # p_{2j}=binom(1/2,j)^2. K and E normalized by 2/pi.
    def K(j):
        return Q(comb(2*j, j)**2, 16**j)
    for j in range(81):
        P = binomial(Q(1, 2), j)**2
        E = K(j)/(1-2*j)
        assert (1-2*j)*P == E
        assert 2*j*P == E-K(j)+(K(j-1) if j else 0)
    print("81 terms in each elliptic identity checked")


if __name__ == "__main__":
    cut_spectra(2, 4)
    cut_spectra(3, 3)
    pauli_checks()
    elliptic_coefficients()
