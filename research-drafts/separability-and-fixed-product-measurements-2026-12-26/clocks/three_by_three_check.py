"""Exact symbolic checks for three-by-three.tex. Uses SymPy."""
import sympy as sp


def barrier():
    x, y, a, b, c, l, m, n = sp.symbols("x y a b c l m n", real=True)
    half = sp.Rational(1, 2)
    mu = sp.Rational(1, 7)
    Y = sp.Matrix([[half, y], [y, half]])
    Z = sp.Matrix([[a, b], [b, c]])
    J = sp.Matrix([[l, 0], [m, n]])
    inv = (Y*Z+Z*Y)/2 - sp.eye(2)
    chol = J*J.T - Y
    # Objective (y-x)^2 + mu*(trace - log det).
    equations = sp.Matrix([2*(y-x) - 2*mu*b,
                           inv[0, 0], inv[0, 1], inv[1, 1],
                           chol[0, 0], chol[0, 1], chol[1, 1]])
    unknowns = [y, a, b, c, l, m, n]
    jac = equations.jacobian(unknowns)
    for y0 in [sp.Rational(j, 12) for j in range(-5, 6)]:
        Y0 = Y.subs(y, y0)
        Z0, J0 = Y0.inv(), Y0.cholesky()
        x0 = y0 - mu*Z0[0, 1]
        sub = {x: x0, y: y0, a: Z0[0, 0], b: Z0[0, 1], c: Z0[1, 1],
               l: J0[0, 0], m: J0[1, 0], n: J0[1, 1]}
        assert equations.subs(sub).is_zero_matrix
        assert jac.subs(sub).det() != 0
        dy_dx = -(jac.subs(sub).inv()*equations.diff(x))[0]
        assert dy_dx == 1 / (1 + mu*(half**2+y0**2)/(half**2-y0**2)**2)
    print("11 barrier solutions with invertible Jacobian and correct implicit derivative.")


def homogeneous():
    a, b, c, d, e, f = sp.symbols("a b c d e f", real=True)
    terms = [a*a*c*c*e*e, b*b*d*d*e*e, a*a*d*d*f*f, b*b*c*c*f*f]
    assert sp.prod(terms) == (a*b*c*d*e*f)**4
    G = sum(terms) - 4*a*b*c*d*e*f
    assert G.subs({a: 1, c: 1, e: 1}) == 1+b*b*d*d+d*d*f*f+f*f*b*b-4*b*d*f
    t = sp.symbols("t")
    assert sp.Poly(G.subs({a: t, c: t, e: t}), t, b, d, f).is_homogeneous
    print("Three-party chart, homogeneity and nonnegativity identity.")


if __name__ == "__main__":
    barrier()
    homogeneous()
