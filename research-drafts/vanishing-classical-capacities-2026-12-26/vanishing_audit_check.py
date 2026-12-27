"""Independent matrix checks, with NumPy. All entries are small Gaussian integers."""
from itertools import product
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

I = np.eye(2, dtype=complex)
X, Z = I[::-1], np.diag([1, -1])


def tensor(*args):
    a = np.ones((1, 1), dtype=complex)
    for factor in args:
        a = np.kron(a, factor)
    return a


def word(label, n):
    # Low bit first. Use a real, possibly anti-Hermitian convention.
    return tensor(*[np.linalg.matrix_power(X, label >> (2*j) & 1) @
                    np.linalg.matrix_power(Z, label >> (2*j+1) & 1)
                    for j in range(n)])


# One control, two targets of two qubits, nonstandard target axes.
axes = ((1, 6, 4, 8), (3, 2, 5, 8))
bases = (((1, 0), (0, 1)), ((1, -1j), (1, 1j)))
scales = (1, 2)  # squared norms of measurement bras


def kraus(j):
    for bit, bra in enumerate(bases[j]):
        kick = word((7, 13)[j] * bit, 2)
        for discard in np.eye(4):
            yield tensor(bra, kick, discard) if j == 0 else tensor(bra, discard, kick)


def matrix_test():
    eye = np.eye(32)
    ops = [np.array(list(kraus(j))) for j in range(2)]
    generators = [tensor(p, np.eye(16)) for p in (X, Z)]
    for j in range(2):
        assert np.array_equal(sum(k.conj().T @ k for k in ops[j]), scales[j]*eye)
        for a in axes[j]:
            g = sum(k.conj().T @ word(a, 2) @ k for k in ops[j]) / scales[j]
            assert np.array_equal(g.conj().T @ g, eye)
            generators.append(g)

    # Recover dual coordinates by conjugation signs.
    dual = {}
    for w in range(1024):
        p = word(w, 5)
        y = 0
        for i, g in enumerate(generators):
            if np.array_equal(p @ g, -g @ p):
                y |= 1 << i
            else:
                assert np.array_equal(p @ g, g @ p)
        assert y not in dual
        dual[y] = p

    for j in range(2):
        shift = 2 + 4*j
        # Flattened matrices are Kraus vectors on a Bell input.
        reps = np.vstack([(ops[j] @ dual[v << shift]).reshape(8, 128)
                          for v in range(16)])
        assert np.array_equal(reps @ reps.conj().T, 4*scales[j]*np.eye(128))
        for y, p in dual.items():
            for m in (0, 1):
                state = dual[m * ((8 << 2) | (8 << 6))] @ p.conj().T
                vec = (ops[j] @ state).reshape(8, 128)
                sector = ((y >> shift) & 15) ^ (8*m)
                change = vec @ reps[8*sector:8*sector+8].conj().T
                assert np.array_equal(change @ change.conj().T,
                                      (4*scales[j])**2 * np.eye(8))


def noise_test():
    # F_8 = F_2[x]/(x^3+x+1). Reduce after carryless multiplication.
    def noise(h, u):
        x = 0
        for i in range(3):
            if (u >> i) & 1:
                x ^= h << i
        while x >= 8:
            x ^= 11 << (x.bit_length() - 4)
        return u | ((x & 1) << 3)

    for h in range(8):
        rows = [{noise(h, u) ^ (m << 3) for u in range(8)} for m in (0, 1)]
        assert rows[0].isdisjoint(rows[1]) and len(rows[0] | rows[1]) == 16
    for v in range(1, 16):
        signs = [sum((-1)**((v & noise(h, u)).bit_count() % 2)
                     for u in range(8)) for h in range(8)]
        assert set(signs) <= {0, 8}
        assert signs.count(8) == (v >> 3)
    # Without access to the flag there really are collisions.
    assert any(noise(h, 1) == noise(k, 1) ^ 8 for h, k in product(range(8), repeat=2))


if __name__ == "__main__":
    matrix_test()
    noise_test()
    print("PASS: 2 branches, 1024 errors, 2 messages, 8 selected flags, hidden-flag collision")
