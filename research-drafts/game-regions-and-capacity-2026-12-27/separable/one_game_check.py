"""Finite rational checks for one-game.tex. Run with leancap-run python3 -B."""
from itertools import product

from sympy import Matrix, Rational as R, diag, eye, zeros


def future(digits, b):
    h = [R(0)] * (len(digits) + 1)
    for j in reversed(range(len(digits))):
        h[j] = digits[j] + h[j + 1]/b
    return h


def noncommuting():
    b = 3
    i = eye(b)
    # Exact domain partition. These transitions do not have a common range.
    vectors = [Matrix([1, 0, 0]), Matrix([3, 4, 0])/5, Matrix([0, 5, 12])/13]
    w = [v*i[:, a].T for a, v in enumerate(vectors)]
    assert sum((x.T*x for x in w), zeros(b)) == i

    def transition(x):
        return sum((u*x*u.T for u in w), zeros(b))/b

    e = [i-transition(i)]
    for _ in range(9):
        e.append(transition(e[-1]))
    assert e[0]*e[1] != e[1]*e[0]
    assert all(x.trace() == (b-1)*R(1, b)**t for t, x in enumerate(e))
    s = Matrix([[6, 1, -2], [1, 5, 0], [-2, 0, 4]])
    assert s.is_positive_definite

    def phi(x):
        return (s*s*x).trace()/(s*s).trace()

    n = 0
    for digits in product((0, 1), repeat=7):
        h = future(digits, b)
        y = h[0]*R(b-1, b)
        g = sum((h[t+1]*e[t] for t in range(len(digits))), -h[0]*i)
        r = sum((v*e[t] for t, v in enumerate(digits)), zeros(b))
        correction = transition(g)-g/b
        assert correction == r-y*i
        assert phi(r)-phi(correction) == y
        assert correction.trace() == 0
        n += int(bool(phi(r) > y))
    assert n > 0
    return n


def string_clock():
    b, length = 3, 3
    words = list(product(range(b), repeat=length))
    times = [next((i for i, z in enumerate(w) if z), length) for w in words]
    image = [words.index((0,)+w[:-1]) for w in words]
    assert all(times[k] == min(times[j]+1, length) for j, k in enumerate(image))
    masses = [times.count(t)*R(1, len(words)) for t in range(length+1)]
    for digits in product((0, 1), repeat=length):
        h = future(digits, b)
        av = sum(masses[t]*v for t, v in enumerate(digits))
        assert av == R(b-1, b)*h[0]
        for j, k in enumerate(image):
            t = times[j]
            value = digits[t] if t < length else 0
            assert h[t] == value + h[times[k]]/b
            assert b*(h[t]-value)-h[0] == h[times[k]]-h[0]


def readings():
    i = eye(2)
    x, z = Matrix([[0, 1], [1, 0]]), diag(1, -1)
    for p in (zeros(2), i, (i+x)/2, (i+z)/2):
        u = 2*p-i
        cells = []
        for sign in (1, -1):
            def graph(a):
                return Matrix.vstack(Matrix.hstack(i, sign*a), Matrix.hstack(sign*a.T, i))/2
            a, d = graph(i), graph(u)
            assert a*d == d*a
            j = a*d
            assert j**2 == j
            cells.append(j)
        assert sum(cells, zeros(4)) == diag(p, p)
    # The difference-of-projections identity for diagonal D.
    for c, s in ((R(3, 5), R(4, 5)), (R(5, 13), R(12, 13)), (R(20, 29), R(21, 29))):
        d, f = diag(c, s), diag(s, c)
        m = [Matrix.vstack(Matrix.hstack(i+h*d, f), Matrix.hstack(f, i-h*d))/2
             for h in (1, -1)]
        assert all(a**2 == a for a in m)
        difference = m[0]-m[1]
        assert difference == diag(d, -d)
        v = diag(x, i)
        assert v.T*difference*v-difference == diag(x.T*d*x-d, zeros(2))


def copies():
    # All sign assignments on two copy classes, every cyclic degree.
    n = 5
    count = 0
    for a in product((-1, 1), repeat=n):
        for b in product((-1, 1), repeat=n):
            x, y = R(sum(a), n), R(sum(b), n)
            for degree in range(1, n+1):
                pairs = [(j, (j+t) % n) for j in range(n) for t in range(degree)]
                mean = R(sum(a[j]*b[k] for j, k in pairs), len(pairs))
                assert R(sum(a[j] for j, _ in pairs), len(pairs)) == x
                assert R(sum(b[k] for _, k in pairs), len(pairs)) == y
                assert (mean-x*y)**2 <= (1-x*x)*(1-y*y)
                if degree == n:
                    assert mean == x*y
                count += 1
    return count


if __name__ == "__main__":
    print("First-order correction tested on 128 payment lists,", noncommuting(),
          "raw expectations above the tracial one.")
    string_clock()
    readings()
    print("Clock and projection identities passed.", copies(), "regular graph averages checked.")
