"""Independent finite tests for vanishing-audit.tex. Run python3 -B, with NumPy.

Pauli matrix arithmetic uses Gaussian integers and powers of two. All tested
matrix entries and partial sums are exactly representable by complex128.
No rounding, eigenvalue threshold, or approximate equality is used.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

import numpy as np


def parity(x):
    return x.bit_count() % 2


def mul(a, b, modulus):
    result = 0
    for power in range(b.bit_length()):
        if b >> power & 1:
            result ^= a << power
    while result.bit_length() >= modulus.bit_length():
        result ^= modulus << (result.bit_length() - modulus.bit_length())
    return result


def spectrum():
    # All projections to the low k bits for the parameters 2b=l+k, k<=l.
    for l, poly in [(2, 7), (3, 11), (4, 19), (5, 37), (6, 67), (7, 131)]:
        q = 1 << l
        assert all(len({mul(x, y, poly) for y in range(q)}) == q
                   for x in range(1, q))
        cubes = [mul(mul(x, x, poly), x, poly) for x in range(q)]
        for c in range(1, q):
            # Integer Walsh transform over the first component.
            row = [1 - 2 * parity(c & y) for y in cubes]
            for p in range(l):
                for j in range(q):
                    if not (j >> p & 1):
                        h = j ^ (1 << p)
                        row[j], row[h] = row[j] + row[h], row[j] - row[h]
            assert sum(x*x for x in row) == q*q
            assert max(x*x for x in row) <= (2 if l % 2 else 4) * q
        for k in range(1 + (l + 1) % 2, l+1, 2):
            for x, m in product(range(q), range(1 << k)):
                received = x | (((cubes[x] % (1 << k)) ^ m) << l)
                assert (received >> l) ^ (cubes[received % q] % (1 << k)) == m


# A control qubit and two two-qubit targets. X and Y bases include a complex
# basis; label bits within each qubit are X, Z in that order.
I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Z = np.diag([1, -1]).astype(complex)
PAULI = (I, X, Z, 1j * X @ Z)
AXES = (1, 3)
MASKS = (13, 11)


def pauli(label, n):
    out = np.ones((1, 1), dtype=complex)
    for p in range(n):
        out = np.kron(out, PAULI[(label >> (2*p)) & 3])
    return out


def swap(v):
    return ((v & 0x155) << 1) | ((v & 0x2aa) >> 1)


def physical(v):
    val = v
    for j in range(2):
        if parity((v >> (2+4*j)) & MASKS[j]):
            val ^= AXES[j]
    return val


def physical_matrices():
    labels = range(1024)
    matrices = np.stack([pauli(x, 5) for x in labels])
    basis = [physical(1 << i) for i in range(10)]
    # Obtain every dual displacement from actual physical commutators.
    inverse = {}
    for x in labels:
        y = sum(parity(swap(x) & w) << i for i, w in enumerate(basis))
        inverse[y] = x
    assert len(inverse) == 1024
    for i, w in enumerate(basis):
        for k in range(10):
            v = matrices[inverse[1 << k]]
            a = matrices[w]
            assert np.array_equal(v @ a, (-1)**(i == k) * (a @ v))

    for j, axis in enumerate(AXES):
        shift = 2+4*j
        # This intentionally tests measurement/displacement in physical
        # coordinates, rather than assuming the graph-coordinate restoration.
        displacement = pauli(swap(MASKS[j]) << (4*j), 4)
        unitary = (np.kron(I + PAULI[axis], np.eye(16)) +
                   np.kron(I - PAULI[axis], displacement)) / 2
        assert np.array_equal(unitary @ unitary.conj().T, np.eye(32))
        for v in labels:
            t = (v >> shift) & 15
            operated = unitary @ matrices[physical(v)] @ unitary.conj().T
            blocks = operated.reshape(2, 4, 4, 2, 4, 4)
            reduced = np.einsum("abcadc->bd" if j == 0 else "abcabd->cd", blocks)
            if v == t << shift:
                assert np.array_equal(reduced, 8*pauli(t, 2))
            else:
                assert not np.any(reduced)
        # Orthogonality on the complement and survival on this block imply
        # the entire twirl equality, including on inputs with a reference.
        assert {v for v in labels if all(not parity(v & (1 << p))
                for p in range(10) if not shift <= p < shift+4)} == {
                    x << shift for x in range(16)}
    # Vectorizing the Bell input after the second channel gives the matrix
    # product below. Test every dual noise label, even ones of probability 0.
    for msg in range(2):
        a = ((msg << 3) << 2) | ((msg << 3) << 6)
        for y in labels:
            obtained = matrices[inverse[a]] @ matrices[inverse[y]].conj().T
            wanted = matrices[inverse[a ^ y]]
            assert abs(np.vdot(wanted, obtained))**2 == 32**2
        for h, u in product(range(9), range(8)):
            # h=8 denotes the unflagged cubic, others are all linear flags.
            def low(x):
                return mul(h if h < 8 else mul(x, x, 11), x, 11) & 1
            rcv = u | ((low(u) ^ msg) << 3)
            assert ((rcv >> 3) ^ low(rcv & 7)) == msg


def projection_moments():
    # In dimension four there are 15 Lagrangians, each with four cosets.
    lag = {frozenset((0, a, b, a ^ b)) for a, b in combinations(range(1, 16), 2)
           if not parity(a & swap(b))}
    assert len(lag) == 15
    cosets = set()
    for group in lag:
        for i in range(16):
            cosets.add(sum(1 << (x ^ i) for x in group))
    assert len(cosets) == 60
    for size in (4, 8):
        lam = size // 4
        for support in combinations(range(16), size):
            mask = sum(1 << x for x in support)
            counts = Counter((mask & c).bit_count() for c in cosets)
            assert sum(x*n for x, n in counts.items()) == 60*lam
            assert 5*sum((x-lam)**2*n for x, n in counts.items()) == 60*lam*(4-lam)
            assert sum((x-lam)**2*(x+lam)*n for x, n in counts.items()) <= 300*lam**2
            assert sum(Fraction(n*(x-lam)**2, x+lam)
                       for x, n in counts.items()) >= Fraction(60, 45)


def offsets():
    # For a fixed past and fixed other bases, check the bijection of settings.
    counts = Counter()
    for h, k in product(range(4), repeat=2):
        memories = []
        for i in range(2):
            targets = {(0, 0, h ^ i), (2, 1, k ^ i)}
            targets.update((1, i, s) for s in range(4))
            assert all(targets.isdisjoint(other) for other in memories)
            memories.append(targets)
            for seed in range(4):
                counts[i, h ^ i, seed, k ^ i] += 1
    assert len(counts) == 2*4**3 and set(counts.values()) == {1}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    offsets()
    spectrum()
    physical_matrices()
    projection_moments()
    print("Passed: offsets, cubic spectra, physical restoration, Bell shifts, coset moments.")
