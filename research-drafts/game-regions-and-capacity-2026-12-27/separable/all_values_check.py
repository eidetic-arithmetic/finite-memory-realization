"""Exact finite tests for all-values.tex. Run with Python 3 and SymPy."""
from fractions import Fraction as F
from itertools import product
from sympy import I, Matrix, Rational, diag, eye, zeros, simplify, sqrt, symbols


def check_matchings():
    for m in range(2, 70, 2):
        pairs = {(i, i) for i in range(m)}
        for j in range(m - 1):
            edges = {(m - 1, j)}
            edges.update(((j + h) % (m - 1), (j - h) % (m - 1))
                         for h in range(1, m // 2))
            edges |= {(b, a) for a, b in edges}
            assert len(edges) == m and len({a for a, b in edges}) == m
            assert not pairs & edges
            pairs |= edges
        assert pairs == set(product(range(m), repeat=2))


def check_triangle():
    eta = F(1, 5)
    step = F(1, 2 ** 35)
    alpha = [F(2, 3), F(3, 5)]
    beta = [F(1, 4997), F(1, 127)]
    l, m = (step / x for x in beta)
    for i, j in product(range(1, 37), repeat=2):
        u, v = F(i, 37), F(j, 37)
        if not eta * v < u < v:
            continue
        f, g = (step * (x // step) for x in (u, v))
        a, b = (u - f) / step, (v - g) / step
        shift = l * alpha[0] + m * alpha[1]
        x, y = f - shift, g - step - shift
        sep = (y - x) / (1 - eta)
        one = y - sep
        zero = 1 - l - m - one - sep
        assert min(sep, one, zero) >= 0
        assert l * (alpha[0] + beta[0] * a) + m * alpha[1] + eta * sep + one == u
        assert l * (alpha[0] + beta[0]) + m * (alpha[1] + beta[1] * b) + sep + one == v
    for u in [F(i, 37) for i in range(8, 37)]:
        f = step * (u // step)
        a = (u - f) / step
        x = (f - l * alpha[0]) / (1 - l)
        t = (x - eta) / (1 - eta)
        assert 0 < t < 1
        assert l * (alpha[0] + beta[0] * a) + (1 - l) * (t + (1 - t) * eta) == u
        assert l + (1 - l) * (t + (1 - t)) == 1


def effects(units):
    identity = eye(units[0].rows)
    t = identity
    result = []
    for u in units:
        assert u.H * u == identity
        k, j = (identity - u) / 2, (identity + u) / 2
        result.append(t.H * k.H * k * t)
        t = j * t
    result.append(t.H * t)
    assert sum(result, zeros(identity.rows)).applyfunc(simplify) == identity
    return result


def check_measurements():
    r = Matrix([[3, -4, 0], [4, 3, 0], [0, 0, 5]]) / 5
    v = Matrix([[0, I, 0], [0, 0, 1], [-1, 0, 0]])
    assert r * v != v * r
    e = effects([r, v, v.H * r * v])
    assert any((a * b - b * a).applyfunc(simplify) != zeros(3) for a, b in product(e, repeat=2))
    p = [r[:, i] * r[:, i].H for i in range(3)]
    assert effects([eye(3) - 2 * a for a in p[:2]]) == p
    # Simultaneously winning and deciding to play. Here W does not
    # commute with the two upper bounds on the individual participation.
    import sympy as sp
    a = (p[0] + diag(1, 0, 0)) / 2
    b = (p[1] + diag(1, 0, 0)) / 2
    w = sp.kronecker_product(p[0], p[1]) / 4
    ab = sp.kronecker_product(a, b)
    assert ab * w != w * ab
    assert (ab - w).is_positive_semidefinite
    assert (eye(9) / 4 - w).is_positive_semidefinite
    majorant = (sp.kronecker_product(a, eye(3)) + sp.kronecker_product(eye(3), b)) / 4
    assert (majorant - w).is_positive_semidefinite


def check_spectra():
    # Two independent cyclic subgroups. A one-step shift loses a column
    # on each boundary of a square. Check both residual norms exactly.
    for n in (1, 2, 5, 17):
        for z in (Rational(1), Rational(-1), I, -I):
            vec = {(i, j): z ** (-j) / n for i, j in product(range(n), repeat=2)}
            for (u, v), phase in [((1, 0), 1), ((0, 1), z)]:
                residual = sum(abs(vec.get((i-u, j-v), 0) - phase * vec.get((i, j), 0))**2
                               for i, j in product(range(n+1), repeat=2))
                assert simplify(residual - Rational(2, n)) == 0
    t = symbols('t')
    # Rational cubic with irrational endpoints from the two interior extrema.
    p = t - t**3
    assert all(simplify(p.diff(t).subs(t, sign/sqrt(3))) == 0 and
               simplify(p.subs(t, sign/sqrt(3)) - 2*sign/(3*sqrt(3))) == 0
               for sign in (1, -1))
    assert p.subs(t, 1) == p.subs(t, -1) == 0


if __name__ == "__main__":
    check_matchings()
    check_triangle()
    check_measurements()
    check_spectra()
    print("Symmetric mixtures, edge weights, sequential effects, selective play and spectra passed")
