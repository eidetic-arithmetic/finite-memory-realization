"""Rational diagnostics for the transfer in schatten-size.tex."""
from itertools import product

from sympy import Matrix, Rational as Q, diag, eye, zeros


def reflection(v):
    x = Matrix(v)
    return eye(len(v))-2*x*x.T/(x.T*x)[0]


def projection_tests():
    d = 3
    ident = eye(d)
    frames = [ident, reflection([1, 2, 3]), reflection([1, -3, 4])]
    pts = {}
    for v in range(6):
        frame = frames[v//2]
        for color in range(3):
            x = frame[:, (color+v) % 3]
            pts[v, color] = x*x.T
        assert sum((pts[v, j] for j in range(3)), zeros(d)) == ident
    pairs = 0
    for (v, c), p in pts.items():
        y = ident-p
        assert (p-y)**2 == ident
        assert p.trace() == 1 and y.trace() == 2
        assert (p-ident/2)**2 == ident/4
        for (w, b), q in pts.items():
            if (v == w and b != c) or (w != v and v//2 == w//2 and c == b):
                assert p*q == zeros(d)
                assert (p+q)**2 == (p-q)**2 == p+q
                assert (p+q).trace() == 2
                pairs += 1
    return pairs


def cut_tests():
    count = 0
    for entries in [(1, 2, 4, 7), (1, 1, 2, 4), (0, 1, 3, 9)]:
        sigma = [Q(x*x, sum(y*y for y in entries)) for x in entries]
        d = len(entries)
        for v in [(1, 2, -1, 3), (2, -1, 1, 0)]:
            u = reflection(v)
            e = u*diag(1, 1, 0, 0)*u.T
            assert e**2 == e
            total, mass, prev = 0, 0, 0
            for level in sorted(set(sigma)):
                p = diag(*[1 if x >= level else 0 for x in sigma])
                # The exact threshold is constant on (prev, level].
                cost = e*p-p*e
                total += (level-prev)*(cost.T*cost).trace()
                mass += (level-prev)*p.trace()
                prev = level
            assert mass == 1
            assert total == sum(abs(sigma[i]-sigma[j])*e[i,j]**2
                                for i, j in product(range(d), repeat=2))
            count += 1
    return count


def resolvent_tests():
    count = 0
    for x, y, z in product(range(1, 5), repeat=3):
        a, b, t = Q(x, 3), Q(y, 3), Q(z, 3)
        gap = a/(t+a)+b/(t+b)-(a+b)/(t+a+b)
        lhs = t*a/(t+a)**2 * b/(t+b)
        rhs = t*b/(t+b)**2 * a/(t+a)
        assert gap >= lhs + rhs
        if a <= t <= 2*a and a <= b:
            assert lhs >= Q(2, 27)
        count += 1
    # A noncommuting matrix example for each choice of eigenvalues.
    for i, j in product(range(1, 5), repeat=2):
        a = diag(0, i, i+1)
        v = reflection([1, 2, 3])
        b = v*diag(j, 0, j+2)*v.T
        t = Q(i+j, 2)
        r = (t*eye(3)+a).inv()
        s = (t*eye(3)+b).inv()
        q = (t*eye(3)+a+b).inv()
        assert r-q == r*v*diag(j, 0, j+2)*v.T*q
        assert (a*(r-q)).trace() >= (t*a*r*r*b*s).trace()
        assert (b*(s-q)).trace() >= (t*b*s*s*a*r).trace()
        count += 1
    return count


if __name__ == "__main__":
    print("Ordered conflicts:", projection_tests())
    print("Spectral integrals:", cut_tests())
    print("Resolvent tests:", resolvent_tests())
