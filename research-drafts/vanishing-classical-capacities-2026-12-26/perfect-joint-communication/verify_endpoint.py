"""Small matrix checks for Exact-Endpoint.tex. Requires NumPy.

The two-block example tests the identities and the possibility of strict
gain, not the asymptotic spreading hypotheses. No optimization is assumed.
"""
from itertools import product
import numpy as np


def entropy(values):
    values = np.asarray(values)
    assert values.min() > -1e-10 and abs(values.sum() - 1) < 1e-9
    pos = values[values > 1e-13]
    return -pos @ np.log2(pos)


def S(rho):
    return entropy(np.linalg.eigvalsh(rho))


def symp(a, b):
    return (((a & 5) & (b >> 1)) ^ ((b & 5) & (a >> 1))).bit_count() % 2


def perp(space):
    return [a for a in range(16) if all(symp(a, b) == 0 for b in space)]


def coset_entropy(p, space):
    return entropy(np.bincount([min(a ^ v for v in space) for a in range(16)],
                               weights=p))


def ketbra(v):
    return np.outer(v, v.conj())


def average_error(rho, operators):
    return sum(w @ rho @ w.conj().T for w in operators) / len(operators)


def check(psi, maximally_entangled):
    rho = ketbra(psi)
    psi_mat = psi.reshape(4, 4)
    b = psi_mat.T @ psi_mat.conj()
    d = 2 - S(b)
    if maximally_entangled:
        assert abs(d) < tol
    probs = abs(bell.conj().T @ psi) ** 2
    deficits = []
    for h in flags:
        kraus = [pauli[z].conj() for z in perp(h)]
        aq = average_error(rho, [np.kron(eye, w) for w in kraus])
        q = average_error(b, kraus)
        env = np.array([[np.trace(w @ b @ v.conj().T) for v in kraus]
                        for w in kraus]) / len(kraus)
        y = 2 - S(q)
        e = 2 - S(env)
        assert -tol < e < d + tol and abs(S(env) - S(aq)) < tol
        per_flag = []
        for g in rows:
            out = average_error(aq, [np.kron(pauli[z], eye) for z in perp(g)])
            delta = 4 - S(out)
            per_flag.append(delta)
            r = {u ^ v for u in g for v in h}
            syndrome = coset_entropy(probs, perp(g & h))
            z_entropy = coset_entropy(probs, r)
            diagonal = np.real(np.diag(bell.conj().T @ out @ bell))
            assert abs(4 - entropy(diagonal) - (1 - syndrome)) < tol
            assert delta <= 1 - syndrome + entropy(probs) - z_entropy + tol
        gamma = (2 - S(aq) + S(q)) / 2 - (np.mean(per_flag) - y)
        assert gamma > -tol
        assert abs(np.mean(per_flag) - (1 + y / 2 + e / 2 - gamma)) < tol
        if maximally_entangled:
            assert np.mean(per_flag) <= 1 + tol
        deficits.extend(per_flag)
    return np.mean(deficits)


tol = 2e-10
single = [np.eye(2), np.array([[0, 1], [1, 0]]), np.diag([1, -1]),
          np.array([[0, -1j], [1j, 0]])]
eye = np.eye(4)
pauli = [np.kron(single[a % 4], single[a // 4]) for a in range(16)]
bell = np.stack([w.ravel() / 2 for w in pauli], axis=1)
rows = [{0, 1, 2, 3}, {0, 4, 10, 14}]
flags = [{0, x, y, x ^ y} for x, y in product((2, 3), (10, 14))]
assert all(len(g & h) == 2 for g, h in product(rows, flags))
rng = np.random.default_rng(280126)
assert all(abs(check(v, True) - 1) < tol for v in bell.T)
for _ in range(32):
    z = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
    u, _ = np.linalg.qr(z)
    check(u.ravel() / 2, True)
    check(z.ravel() / np.linalg.norm(z), False)
pairs = [check((bell[:, 0] + phase * bell[:, a]) / np.sqrt(2), phase == 1j)
         for a in range(1, 16) for phase in (1, 1j)]
assert max(pairs) > 1 + tol
print("16 Bell, 32 other maximally entangled, 32 general, 30 two-label signals")
print("110 signals x 8 flags. Accounting, pinching and sampling checks passed.")
print("Maximum two-label deficit in the small non-spreading example:", max(pairs))


def events(v):
    # Probabilities indexed by (syndrome nonzero, coset nonzero, parity).
    counts = {}
    for g, h in product(rows, flags):
        hit = v not in perp(g & h)
        splits = {symp(v ^ y, y) for y in h if (v ^ y) in g}
        if not hit and splits:
            assert len(splits) == 1
        parity = next(iter(splits)) if not hit and splits else 0
        key = hit, not splits, parity
        counts[key] = counts.get(key, 0) + 1
    return counts


def scores(counts):
    return tuple((counts.get((False, False, j), 0) -
                  counts.get((True, True, 0), 0)) / sum(counts.values())
                 for j in (0, 1))


def combine(c, d):
    out = {}
    for (s, z, j), m in c.items():
        for (t, w, k), n in d.items():
            key = s or t, z or w, 0 if s or t or z or w else j ^ k
            out[key] = out.get(key, 0) + m * n
    return out


distributions = [events(v) for v in range(16)]
for v in range(1, 16):
    a, b = scores(distributions[v])
    assert b <= 0
    for j, gain in enumerate((a, b)):
        assert abs(pairs[2 * (v - 1) + j] - 1 - gain) < tol
for triple in product(range(16), repeat=3):
    if not any(triple):
        continue
    c, d, e = [distributions[v] for v in triple]
    a, b = scores(combine(c, combine(d, e)))
    assert b <= 0
    assert a <= min(max(scores(distributions[v])) for v in triple if v)
assert scores(distributions[2])[0] == .5
print("All 30 phase gains and 4095 nonzero three-site event laws passed.")
