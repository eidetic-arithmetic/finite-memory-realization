"""Finite checks of the cycle contraction and symmetric witness in Section 5."""
import itertools as it
import math
import numpy as np

pauli = [np.eye(2), np.array([[0,1],[1,0]]), np.diag([1,-1]),
         np.array([[0,-1j],[1j,0]])]
rng = np.random.default_rng(28122026)


def permutation(p):
    n = len(p)
    return np.eye(2**n).reshape((2,)*(2*n)).transpose(
        tuple(p)+tuple(range(n,2*n))).reshape(2**n,2**n)


def cycles(p):
    seen = set()
    for i in range(len(p)):
        if i in seen:
            continue
        cycle = []
        while i not in seen:
            cycle.append(i)
            seen.add(i)
            i = p[i]
        yield cycle


def tensor(labels):
    w = np.ones((1,1))
    for i in labels:
        w = np.kron(w, pauli[i])
    return w


for n in range(1, 6):
    dim = 2**n
    sym = np.zeros((dim,dim))
    for p in it.permutations(range(n)):
        mat = permutation(p)
        sym += mat/math.factorial(n)
        parts = list(cycles(p))
        for trial in range(12):
            a, b = rng.integers(0,4,(2,n))
            if trial % 2:
                for c in parts:
                    b[c[0]] ^= np.bitwise_xor.reduce(a[c] ^ b[c])
            overlap = np.trace(tensor(a) @ mat @ tensor(b))/dim
            survives = all(not np.bitwise_xor.reduce(a[c] ^ b[c]) for c in parts)
            assert abs(abs(overlap)**2 - survives*4.**(len(parts)-n)) < 1e-10
    assert np.linalg.norm(sym@sym-sym) < 1e-10
    assert abs(np.trace(sym)-(n+1)) < 1e-10
    x = rng.normal(size=2) + 1j*rng.normal(size=2)
    x /= np.linalg.norm(x)
    y = np.array([1.])
    for _ in range(n):
        y = np.kron(y,x)
    assert abs(abs(np.vdot(y, sym@y))**2/np.vdot(sym,sym)-1/(n+1)) < 1e-10
print("Cycle supports, squared overlaps and symmetric witnesses passed for n=1,...,5")
