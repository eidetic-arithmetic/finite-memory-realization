"""Exact regression for Section 7, including the earlier false trace equality."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def transpose(a):
    return list(zip(*a))


def mul(*args):
    a = args[0]
    for b in args[1:]:
        assert len(a[0]) == len(b)
        a = [[sum(x*y for x, y in zip(row, col)) for col in transpose(b)] for row in a]
    return a


def tr(a):
    assert len(a) == len(a[0])
    return sum(row[i] for i, row in enumerate(a))


def diag(v):
    return [[x if i == j else 0 for j in range(len(v))] for i, x in enumerate(v)]


def kron(a, b):
    return [[x*y for x in row for y in subrow] for row in a for subrow in b]


def vector(a):
    return [[x] for row in a for x in row]


def mix(terms):
    weights, arrays = zip(*terms)
    assert sum(weights) == 1 and min(weights) >= 0
    return [[sum(p*x for p, x in zip(weights, xs)) for xs in zip(*rows)]
            for rows in zip(*arrays)]


def flip():
    h = diag([F(3, 5), F(4, 5)])
    inv = diag([F(5, 3), F(5, 4)])
    c = [[0, 1], [1, 0]]
    f = mul(h, c, h)
    petz = tr(mul(f, f, inv, inv))
    sandwich = tr(mul(f, inv, f, inv))
    assert petz == 1 and sandwich == tr(mul(f, c)) == F(24, 25)
    print("Pauli flip counterexample passed. Old trace 1, corrected trace 24/25.")


def physical():
    # Real representatives for I, X, Z and XZ. Dropping the phase i for
    # Y requires a minus sign when using the same representative twice.
    unit = diag([1, 1])
    x = [[0, 1], [1, 0]]
    z = diag([1, -1])
    basis = [unit, x, z, mul(x, z)]
    signs = [1, 1, 1, -1]
    # A singular 3-by-3 marginal with Schmidt amplitudes (a,b,0).
    states = [(F(3, 5), F(4, 5)), (F(5, 13), F(12, 13)), (1, 0)]
    rotations = states + [(F(7, 25), F(24, 25))]
    tested = 0
    for (a, b), (c, d) in product(states, rotations):
        h = [[a, 0], [0, b], [0, 0]]
        inv = diag([1/F(t) if t else 0 for t in (a, b, 0)])
        rot = [[c, d], [-d, c]]
        psi = vector(mul(h, rot))
        phi = vector(mul(h, x))
        assert tr(mul(psi, transpose(psi))) == tr(mul(phi, transpose(phi))) == 1
        for prob in (F(1), F(3, 7)):
            rho = mix([(prob, mul(psi, transpose(psi))),
                       (1-prob, mul(phi, transpose(phi)))])
            coeff, original = [], []
            for w, sign in zip(basis, signs):
                f = [[sum(w[i][j]*rho[2*r+j][2*s+i] for i, j in product(range(2), repeat=2))
                      for s in range(3)] for r in range(3)]
                cc = mul(inv, f, inv)
                term = sign * tr(mul(f, cc))
                assert 0 <= term <= 1
                coeff.append(term)
                original.append(sign*tr(mul(f, f, inv, inv)))
            assert coeff[0] == 1
            # Compare one direct flagged density-matrix calculation with
            # Parseval on every nonempty subset of the four Pauli errors.
            averaged = F(0)
            for mask in range(1, 16):
                branch = [w for i, w in enumerate(basis) if mask >> i & 1]
                directions = [kron(diag([1]*3), w) for w in branch]
                noisy = mix([(F(1, len(branch)), mul(u, rho, transpose(u))) for u in directions])
                correction = kron(inv, unit)
                direct = 2*tr(mul(noisy, correction, noisy, correction))
                old = 2*tr(mul(noisy, noisy, correction, correction))
                multipliers = [F(sum(1 if mul(w, u) == mul(u, w) else -1 for u in branch),
                                 len(branch)) for w in basis]
                assert direct == sum(t*m*m for t, m in zip(coeff, multipliers))
                assert old == sum(t*m*m for t, m in zip(original, multipliers)) >= direct
                # Probability mask/120. Off-diagonal flag blocks vanish.
                p = F(mask, 120)
                averaged += p*direct
                tested += 1
            # The mixed nonuniform flag state is a direct sum. Work with
            # block traces, so square roots of flag probabilities cancel.
            assert 1 <= averaged <= 4
    print(f"{tested} exact entangled and singular-support branch calculations passed.")


if __name__ == "__main__":
    flip()
    physical()
