"""Checks for susceptibility.tex. Uses SymPy, NumPy and SciPy."""

import numpy as np
import sympy as sy
from scipy.integrate import quad
from scipy.optimize import brentq


def exact_checks():
    x, c, v = sy.symbols("x c v", real=True, positive=True)
    i, pi = sy.I, sy.pi
    # Logarithmic derivative of the deformation in the index variable.
    phase = (x-i*v)/(x+i*v)
    derivative = 1 + sy.diff(phase, x)/(2*pi*i*phase)
    assert sy.simplify(derivative - 1 - v/(pi*(x*x+v*v))) == 0
    # Each entry of the two weighted matrix norms.
    for a, b in [(x, x+c), (x+c, x)]:
        assert sy.simplify(x*(1+b/a)-b).is_nonnegative
    # Rational example of the recentering of a law.
    p = sy.Matrix([2, 3, 1])/6
    s = sy.Matrix([3, 4, 5])/6
    t0 = p.dot(s)
    t = sy.Rational(16, 25)
    theta = (t-t0)/(p.dot(s.applyfunc(lambda a: a*a))-t0*t0)
    p1 = sy.Matrix([q*(1+theta*(a-t0)) for q, a in zip(p, s)])
    assert abs(theta) <= sy.Rational(1, 2)
    assert sum(p1) == 1 and p1.dot(s) == t
    print("Exact phase derivative, norm weights and recentering checked.")


def entropy_check():
    # Generic states with a noncommuting pinching. Each pair of lines has
    # squared integrals summing exactly to 2/pi times the entropy drop.
    rng = np.random.default_rng(1649)

    def state(d):
        z = rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d))
        x = z @ z.conj().T + np.eye(d)
        return x/np.trace(x).real

    def spectral(x):
        vals, u = np.linalg.eigh(x)
        logs = np.log(vals)
        return ((u*logs) @ u.conj().T,
                lambda z: (u*np.exp(logs*z)) @ u.conj().T)

    for d in (2, 3, 5):
        a, b = state(d), state(d)
        refl = np.diag([(-1)**k for k in range(d)])
        a0 = (a+refl @ a @ refl)/2
        b0 = (b+refl @ b @ refl)/2
        la, ap = spectral(a)
        lb, bp = spectral(b)
        la0, ap0 = spectral(a0)
        lb0, bp0 = spectral(b0)
        gap = np.trace(a @ (la-lb)-a0 @ (la0-lb0)).real

        def density(t):
            result = 0
            for k in (0, 1):
                z = 1j*t-k/2
                delta = bp(z) @ ap(-z)-bp0(z) @ ap0(-z)
                if k == 0:
                    diff = delta @ ap(0.5)/np.sinh(np.pi*t)
                else:
                    diff = bp(0.5) @ delta/np.cosh(np.pi*t)
                result += np.linalg.norm(diff)**2
            return result

        ans = sum(quad(density, start, stop, epsabs=1e-12)[0]
                  for start, stop in [(-10, 0), (0, 10)])
        assert abs(ans*float(np.pi)/2-gap) < 1e-11
        print(f"DPI dimension {d}: gap {gap:.8g}, integral {ans:.8g}")


def quadrature_check():
    pi = np.pi
    for a in (1.35, 1, .7):
        for v in (1, .15, .0001):
            roots = np.array([
                n + brentq(lambda x: (n+x)*np.tan(pi*x)-v, 0, .5,
                           xtol=1e-15)
                for n in range(90)])
            lam = np.concatenate([-roots, roots])
            weights = 1/(1+v/(pi*(lam**2+v**2)))
            for y in (0, .25, 1.5):
                sample = a*np.sum(weights/np.cosh(y-a*lam))
                # Independent contour evaluation of the Poisson expansion
                # for K(y-x), poles y+i*pi*(k+1/2) with alternating residues.
                pred = pi
                for n in range(1, 8):
                    for k in range(6):
                        z = y+1j*pi*(k+.5)
                        phase = ((z-1j*a*v)/(z+1j*a*v))**n
                        pred += 4*pi*(-1)**k*(
                            np.exp(2j*pi*n*z/a)*phase).real
                assert abs(pred-sample) < 1e-11
    print("Checked 27 deformed quadratures against pole sums.")


def matched_check():
    pi = np.pi
    p = pi/2
    tests = 0
    for w in (1e-3, 1e-6):
        a1 = pi**2/np.log(1/w)
        for eta, ratio in ((1, .95), (1, .35), (0, 0), (-1, .95),
                           (-1, .55), (-1, .25)):
            u = w*ratio
            d = p*(1-eta*ratio)/(1+eta*ratio)
            def theta(z):
                return np.exp(2j*pi*z/a1)*(z-1j*d)/(z+1j*d)
            assert abs(theta(1j*p)/w-eta*ratio) < 1e-13
            n = np.arange(100)
            x = a1*(n+np.array([brentq(
                lambda t: pi*t-np.arctan2(d, a1*(j+t)), 0, .5, xtol=1e-15)
                for j in n]))
            weights = 1/(1/a1+d/(pi*(x*x+d*d)))
            s = 1/np.cosh(x)
            pred = 2.
            for k in range(8):
                z = 1j*pi*(k+.5)
                der = (2j*pi/a1*theta(z)
                       +np.exp(2j*pi*z/a1)*2j*d/(z+1j*d)**2)
                pred += 4*pi*(-1j*der/(1-theta(z))**2).real
            assert abs(pred-2*weights @ (s*s)) < 1e-11
            if eta < 0:
                a = pi**2/np.log(1/u)
                base = a*(n+.5)
                assert np.all(x > base)
                v = np.log(w/u)
                shift = x/a-(n+.5)
                assert np.all(shift >= .001*v**3*x)
                assert np.all(shift <= 2*v**3*(x+x**3))
            tests += 1
    print("Matched pole, double-pole sum and midpoint shifts checked in",
          tests, "cases.")


if __name__ == "__main__":
    exact_checks()
    entropy_check()
    quadrature_check()
    matched_check()
