"""Reproducible finite checks for coherence.tex, in nats."""

from math import cos, exp, log, sin, sqrt
import numpy as np
from scipy.integrate import quad
from scipy.special import entr

rng = np.random.default_rng(271828)


def unit(x):
    return x / np.linalg.norm(x)


def complex_array(shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


def entropy(x):
    vals = np.linalg.eigvalsh(x)
    assert vals.min() > -1e-11
    return entr(np.maximum(vals, 0)).sum()


def gram(vs, weights):
    rows = np.array([sqrt(p) * x.ravel() for p, x in zip(weights, vs)])
    return rows @ rows.conj().T


def cost(vs, weights):
    total = 0
    for transpose in (False, True):
        zs = [x.T if transpose else x for x in vs]
        parts = [p * z @ z.conj().T for z, p in zip(zs, weights)]
        total += sum(map(entropy, parts)) - entropy(sum(parts))
    return total / 2


def matrices(weights):
    frames = []
    for n in (6, 7):
        frames.append([np.linalg.qr(complex_array((n, 3)))[0] for _ in weights])
    eigs = []
    for p in weights:
        a = np.exp(rng.uniform(-7, 2, size=3))
        eigs.append(p * a / a.sum())
    vs = [(e * np.sqrt(a/p)) @ f.T
          for e, f, a, p in zip(*frames, eigs, weights)]
    values = np.concatenate(eigs)
    objective = 0
    for frame in frames:
        m = np.concatenate(frame, axis=1) * np.sqrt(values)
        g = m.conj().T @ m
        assert abs(entropy(g) - entropy(m @ m.conj().T)) < 1e-11
        exact = entr(values).sum() - entropy(g)
        off = g - np.diag(values)
        np.fill_diagonal(off, 0)

        def integrand(x):
            t = exp(x)
            a = np.sqrt(values+t)
            y = off / a[:, None] / a[None, :]
            return -np.log1p(np.linalg.eigvalsh(y)).sum() * t

        actual, err = quad(integrand, -29, 30, epsabs=1e-10)
        assert err < 1e-7 and abs(actual-exact) < 1e-8
        objective += exact / 2
        if len(weights) == 2:
            a, b = eigs
            u = frame[0].conj().T @ frame[1]
            for t in (.0004, .004, .04):
                c = np.sqrt(a/(a+t))[:, None] * u * np.sqrt(b/(b+t))[None, :]
                for k in (2, 3, 8):
                    lhs = (np.linalg.svd(c, compute_uv=False)**(2*k)).sum()
                    for cutoff in (.001, .01, .1):
                        r = np.abs(c[np.ix_(a>cutoff, b<=cutoff)])**2
                        s = np.abs(c[np.ix_(a<=cutoff, b>cutoff)])**2
                        rhs = (r.sum(axis=1)**k).sum() + (s.sum(axis=0)**k).sum()
                        assert lhs + 1e-13 >= rhs
    assert abs(objective - cost(vs, weights)) < 1e-10
    print(f"{len(weights)} labels, entropy and logdet integral agree at {objective:.10f}")


def perturbations():
    weights = np.array([.2, .3, .5])
    eye = np.eye(4)
    t = 1e-4
    # A dependence involving all three labels in one memory.
    e = [eye[0], eye[1], unit(eye[0]+eye[1])]
    f = [unit(eye[i] + eye[3]) for i in range(3)]
    v = [np.outer(x, y) for x, y in zip(e, f)]
    x = [*v[:2], np.outer(e[2]*cos(t) + eye[2]*sin(t), f[2])]
    assert cost(x, weights) < cost(v, weights) - .01*t*t*log(1/t)
    assert np.linalg.norm(gram(v, weights) - gram(x, weights)) < t*t
    # Direct sums in both memories, with nonorthogonal complex vectors.
    e = [unit(eye[i] + (1+.2j*i)*eye[3]) for i in range(3)]
    v = [np.outer(x, y) for x, y in zip(e, f)]
    new = []
    for i, z in enumerate(v):
        q = eye - np.outer(e[i], e[i].conj())
        r = eye - np.outer(f[i], f[i].conj())
        m = np.stack([(q @ a @ r.T).ravel() for j, a in enumerate(v) if i != j])
        rhs = np.array([np.vdot(a, z) for j, a in enumerate(v) if i != j])
        w = np.linalg.lstsq(m.conj(), rhs, rcond=None)[0].reshape(z.shape)
        assert np.linalg.norm(w @ z.conj().T) < 1e-13
        assert np.linalg.norm(z.conj().T @ w) < 1e-13
        new.append(unit(z+t*w))
    a = gram(v, weights)
    b = (gram(new, weights)+2*t*np.diag(weights))/(1+2*t)
    s = 4*t*t
    fix = a+(1-s)/s*(a-b)
    assert np.linalg.eigvalsh(fix).min() > 0
    assert ((1-s)*cost(new, weights)/(1+2*t) + s*log(3)) < cost(v, weights)
    print("Both memory perturbations passed, including the final positive repair.")


if __name__ == "__main__":
    matrices([.41, .59])
    matrices([.2, .3, .5])
    perturbations()
