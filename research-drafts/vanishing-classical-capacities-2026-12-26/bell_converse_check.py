"""Finite tests for Sections 7-9 of bell-converse.tex. Run with Python 3 and NumPy."""
from itertools import product
from math import comb
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def gf4(a, x):
    t = (x if a & 1 else 0) ^ ((x << 1) if a & 2 else 0)
    return t ^ (7 if t & 4 else 0)


def lines():
    # Two sites, b=2. Enumerate each offset parametrization in both orders.
    field = range(4)
    sites = list(product(field, repeat=2))
    points = {(a, c): {(x, gf4(a, x) ^ c) for x in field} for a, c in sites}
    for e, f in product(sites, repeat=2):
        assert len(points[e] & points[f]) == (4 if e == f else int(e[0] != f[0]))
    for v, x in product(range(2), field):
        seen = set()
        for y, a, h in product(field, repeat=3):
            used = set()
            for i in field:
                pair = [(a, h ^ i)] * 2
                pair[v] = (i, y ^ gf4(i, x))
                assert tuple(pair) not in seen
                seen.add(tuple(pair))
                memory = {(u, 'target', branch) for u, branch in enumerate(pair)}
                memory |= {(u, 'point', p) for u, branch in enumerate(pair)
                           for p in points[branch]}
                memory.remove((v, 'point', (x, y)))
                assert len(memory) == 9 and memory.isdisjoint(used)
                used |= memory
        assert len(seen) == 4**4


def entropy(a):
    p = np.linalg.eigvalsh(a)
    assert p.min() >= -1e-12
    p = p[p > 1e-14]
    return -p @ np.log2(p)


def clifford():
    eye = np.eye(2)
    x = eye[::-1]
    z = np.diag([1, -1])
    y = 1j*x@z
    ops = [np.kron(p, q) for p, q in [(x, eye), (y, eye), (z, x), (z, y)]]
    for i, a in enumerate(ops):
        for j, b in enumerate(ops):
            assert np.array_equal(a@b+b@a, (2*int(i == j))*np.eye(4))
    # Vacuum plus four excitations. A, purifying E, and four memory qubits.
    for p in (0, .03, .25, .5, .97, 1):
        psi = np.zeros((4, 4, 16), complex)
        psi[:, :, 0] = np.sqrt(1-p)*np.eye(4)/2
        for i, a in enumerate(ops):
            psi[:, :, 1 << i] = np.sqrt(p/4)*a/2
        for i, a in enumerate(ops):
            blocks = []
            for s in (1, -1):
                b = np.einsum('ij,jkl->ikl', (np.eye(4)+s*a)/2, psi)
                b = np.moveaxis(b.reshape(4, 4, 2, 2, 2, 2), 5-i, 0).reshape(2, -1)
                blocks.append(b @ b.conj().T)
                off = s*np.sqrt(p*(1-p)/4)
                assert np.allclose(2*blocks[-1], [[1-p/4, off], [off, p/4]],
                                   rtol=0, atol=1e-12)
            gap = 1 - sum(map(entropy, blocks)) + entropy(sum(blocks))
            assert -1e-12 <= gap <= entropy(np.diag([1/8, 7/8])) + 1e-12


def gram_rows():
    # Compare the actual combinatorial row sum with the generating-function
    # bound using integers only. Artificial small b,r,L test the algebra.
    for b, r, L in ((8, 4, 2), (12, 7, 4), (16, 10, 2)):
        s = r-L//2-1
        for n, M in product(range(1, 6), range(2, 7)):
            total = 0
            for k in range(n*M+1):
                for u in range(k+1):
                    power = n*b-(r-L//2)*k+min(0, (b//2)*(k-n-u))
                    total += (comb(k, u)*comb(n*M-k, u)) << (power+b*n*M)
            bound = ((1 << s)+1)**(n*M) << (1+n*(b-s)+(b-s)*n*M)
            assert total <= bound


if __name__ == "__main__":
    lines()
    clifford()
    gram_rows()
    print("PASS: GF(4) offsets, disjoint memories, Clifford states, Gram row sums")
