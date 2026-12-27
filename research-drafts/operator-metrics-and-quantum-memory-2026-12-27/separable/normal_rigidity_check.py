"""Small matrix checks for Normal-Rigidity.md. Use Python 3 with NumPy."""
from itertools import product
import numpy as np


def polar(x):
    u, s, vh = np.linalg.svd(x, full_matrices=False)
    return u @ vh, (u*s) @ u.conj().T, (vh.conj().T*s) @ vh


def phase(rng, n):
    def draw():
        t = rng.normal(size=(n, n+1))+1j*rng.normal(size=(n, n+1))
        return t/np.linalg.norm(t)/np.sqrt(2)
    t0, t1 = draw(), draw()
    u, a, x = polar(t0)
    v, b, y = polar(t1)
    d = u @ v.conj().T
    err = np.trace(a @ (np.eye(n)-d) @ b @ (np.eye(n)-d.conj().T))
    expected = np.trace(a @ b)+np.trace(x @ y)-2*np.vdot(t1, t0).real
    assert np.allclose(err, expected)
    assert np.linalg.norm(t0 @ t1.conj().T-a@b, ord='nuc')**2 <= err.real+1e-11


def modes(m, a, beta):
    # The zero bit, when present, comes after all positive ones.
    freq = 2*a*(np.arange(m)+(beta or 1))
    n = 2**m
    lower = np.zeros((m, n, n))
    energy = np.zeros(n)
    parity = np.diag([(-1)**x.bit_count() for x in range(n)])
    for j, w in enumerate(freq):
        for x in range(n):
            if x >> j & 1:
                lower[j, x-(1 << j), x] = (-1)**((x % (1 << j)).bit_count())
                energy[x] += w
    p = np.exp(-energy)
    p /= p.sum()
    w = 2/np.cosh(freq/2)
    w /= w.sum()+(beta == 0)
    z = 1-w.sum() if beta == 0 else 0
    v = np.einsum('j,jab->ab', np.sqrt(w), lower+lower.transpose(0, 2, 1))
    x = np.array([[0., 1.], [1., 0.]])
    v = np.kron(v, np.eye(2))+np.sqrt(z)*np.kron(parity, x)
    assert np.allclose(v @ v, np.eye(2*n))
    q = np.kron(p, [.5, .5] if beta == 0 else [.7, .3])
    root = np.diag(np.sqrt(q))
    ratios = np.log(q[:, None]/q[None, :])
    grade = np.kron(parity, np.diag([1., -1.]))
    assert np.allclose(v@grade, -grade@v)

    ops = []
    for j, om in enumerate(freq):
        g = np.exp(-.5*(ratios-om)**2)*np.sinc((ratios-om)/(2*a))/np.sqrt(w[j])
        op = v*g
        assert np.allclose(op, np.kron(lower[j], np.eye(2)))
        assert np.allclose(op @ root, np.exp(-om/2)*root @ op)
        ops.append(op)
    ident = np.eye(2*n)
    columns = []
    for op, om in zip(ops, freq):
        r = np.exp(-om/2)
        pt = 1/np.sqrt(1+r*r)
        col = [[pt*(ident-op.T @ op), pt*op],
               [r*pt*op.T, r*pt*(ident-op @ op.T)]]
        assert np.allclose(sum(k.T @ k for row in col for k in row), ident)
        assert np.allclose(sum(r**(2*(b-d))*k @ k.T for d, row in enumerate(col)
                               for b, k in enumerate(row)), ident)
        for d, row in enumerate(col):
            for b, k in enumerate(row):
                assert np.allclose(k @ root, r**(b-d)*root @ k)
        columns.append(col)
    blocks = []
    for s, d in product(range(n), repeat=2):
        k = ident
        for j, col in enumerate(columns):
            bit = (s >> j) & 1
            sign = (-1)**(bit*(d % (1 << j)).bit_count())
            k = sign*col[(d >> j) & 1][bit] @ k
        blocks.append(k)
    u = np.vstack(blocks)
    assert np.allclose(u.T @ u, ident)
    for j, op in enumerate(ops):
        c = np.kron(lower[j], np.eye(n*2*n))
        assert np.allclose(c @ u, u @ op)
        assert np.allclose(c.T @ u, u @ op.T)
    out_grade = np.kron(parity, np.kron(parity, grade))
    assert np.allclose(u @ grade, out_grade @ u)
    # Reset bits are purified with a fixed sign for each pair of occupations.
    rest = np.zeros(n*n)
    for d in range(n):
        k = d.bit_count()
        rest[(n+1)*d] = (-1)**(k*(k-1)//2)*np.sqrt(p[d])
    expected = np.kron(np.eye(n), np.kron(rest[:, None], np.eye(2)))
    assert np.allclose(u, expected)
    flip = np.einsum('j,jab->ab', np.sqrt(w), lower+lower.transpose(0, 2, 1))
    zero = np.kron(parity, np.kron(parity, x))
    target = np.kron(flip, np.eye(n*2*n))+np.sqrt(z)*np.kron(parity, zero)
    assert np.allclose(u @ v, target @ u)
    # Check both blocks and their product using the same parity restriction.
    plus = np.diag(grade) > 0
    out = np.diag(out_grade) > 0
    up = u[np.ix_(out, plus)]
    on = root[np.ix_(plus, plus)]
    off = (v @ root @ v)[np.ix_(plus, plus)]
    r0 = (expected @ root @ expected.T)[np.ix_(out, out)]
    neg = target @ expected
    r1 = (neg @ root @ neg.T)[np.ix_(out, out)]
    assert np.allclose(up @ on @ off @ up.T, r0 @ r1)


if __name__ == '__main__':
    rng = np.random.default_rng(2712)
    for n in range(1, 17):
        phase(rng, n)
    for args in product((1, 2, 3), (.13, .6, 1.1, 2.2), (0., .5)):
        modes(*args)
    print("16 polar identities and 24 full extractions passed")
