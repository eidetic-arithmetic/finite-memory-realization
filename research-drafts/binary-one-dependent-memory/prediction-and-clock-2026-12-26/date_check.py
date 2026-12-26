"""Exact polynomial, Fourier-support, and constant checks for the timecp example."""

import sympy as s


X, Y, Z = s.symbols("X Y Z", real=True)
eps = s.Rational(1, 8)
h = X**2 * Y**2 + X**2 * Z**2 + Y**2 * Z**2 + eps * X * Y * Z
D = Z - X - Y


def check_formulas():
    first = (Y * Z)**2 + sum(
        (X**2 + sign * eps * X / 2) * (Y + sign * Z)**2 / 2
        for sign in (1, -1)
    )
    g = s.Rational(1, 2) + X
    V = Z - Y - g
    second = (Y * Z + eps * X / 2)**2 + X**2 * (
        (Y + Z)**2 / 2 + V**2 / 2 + g * V + g**2 / 2 - eps**2 / 4
    )
    assert s.expand(h - first) == s.expand(h - second) == 0
    assert s.Rational(1, 16) - eps / 8 == s.Rational(3, 64)
    assert s.Rational(1, 32) - eps**2 / 4 == s.Rational(7, 256)
    # L=5000(k+2), radii 32j/L and weight Lipschitz constant at most two.
    assert 2 * s.Rational(32, 5000) < s.Rational(7, 256)

    u = s.Matrix([X * Y, X * Z, Y * Z])
    mixing = s.Matrix([[0, -1, -1], [-1, 0, 1], [-1, 1, 0]]) / 2
    constant_gram = s.eye(3) / 2 + eps * mixing
    assert all(constant_gram[:j, :j].det() > 0 for j in range(1, 4))
    multiplied = ((D - s.Rational(1, 2)) * u.dot(u)
                  + u.dot(constant_gram * u))
    assert s.expand(D * h - multiplied) == 0
    print("Both slot formulas, positive weight margins, and response Gram identity verified.")


def check_frequencies():
    t = s.symbols("t1:4", nonzero=True)
    x, y, sine3 = [(a - a**-1) / (2 * s.I) for a in t]
    rational_h = h.subs({X: x, Y: y, Z: s.Rational(3, 2) + x + y + sine3})
    polynomial = s.Poly(s.expand(rational_h * s.prod(a**4 for a in t)), *t)
    support = {tuple(m - 4 for m in monomial): coefficient
               for monomial, coefficient in polynomial.terms()}
    assert len(support) == 101
    assert support[(0, 0, 0)] == s.Rational(17, 4)
    assert sum(map(abs, support.values())) == s.Rational(673, 16)
    assert min(map(abs, support.values())) == s.Rational(1, 64)
    assert max(sum(map(abs, frequency)) for frequency in support) == 4
    assert all(support[tuple(-m for m in frequency)] == s.conjugate(coefficient)
               for frequency, coefficient in support.items())
    # A concrete scale guarantees the Fourier dominance of 1 - kappa*h.
    kappa = s.Rational(1, 128)
    assert kappa * sum(map(abs, support.values())) < 1
    print("101 signed Fourier frequencies; total coefficient mass 673/16.")


if __name__ == "__main__":
    check_formulas()
    check_frequencies()
