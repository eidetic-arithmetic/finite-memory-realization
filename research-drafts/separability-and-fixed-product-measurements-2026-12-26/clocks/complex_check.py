"""Finite Jacobian and L^2 norm checks for complex.tex. Requires SymPy."""
import sympy as sp


def check_slopes():
    for m in (1, 3, 5):
        for u, v in ((1, 0), (0, 2), (2, -3), (-4, -5)):
            # (a-ib)(u+iv) has real Jacobian [[u,v],[v,-u]].
            J = sp.diag(*[sp.Matrix([[u, v], [v, -u]]) for _ in range(m)])
            assert J.T*J == (u*u+v*v)*sp.eye(2*m)
            assert abs(J.det()) == (u*u+v*v)**m


def check_cube(n):
    # Exact integration with normalized measure on [-1,1]^n. The basis
    # 1, x_i, (3x_i^2-1)/2, x_i*x_j is orthogonal, with entries bounded
    # by one. Its inverse squared norms sum to a uniform evaluation bound.
    one = (0,)*n
    basis = [{one: 1}]
    unit = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    for i, e in enumerate(unit):
        basis.append({e: 1})
        basis.append({one: -sp.Rational(1, 2), tuple(2*x for x in e): sp.Rational(3, 2)})
        for d in unit[:i]:
            basis.append({tuple(x+y for x, y in zip(d, e)): 1})

    def inner(f, g):
        return sum(a*b*sp.prod(sp.Rational(1, k+1) if k % 2 == 0 else 0 for k in
                               (x+y for x, y in zip(e, d)))
                   for e, a in f.items() for d, b in g.items())

    for i, f in enumerate(basis):
        assert all(inner(f, g) == 0 for g in basis[:i])
    assert sum(1/inner(f, f) for f in basis) == 1 + 8*n + 9*sp.binomial(n, 2)
    assert len(basis) == sp.binomial(n+2, 2)
    # Degree-two univariate interpolation in each coordinate.
    assert sp.Matrix([[1, t, t*t] for t in (-1, 0, 1)]).det() != 0


if __name__ == "__main__":
    check_slopes()
    for n in (1, 2, 4, 6, 12):
        check_cube(n)
    print("Checked 12 slope Jacobians and degree-two cube estimates through dimension 12.")
