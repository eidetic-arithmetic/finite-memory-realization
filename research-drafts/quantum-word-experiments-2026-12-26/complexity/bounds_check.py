"""Exact finite checks for bounds.tex. No numerical SDP or oracle calls.

Use a toy integer polynomial in place of the fixed universal polynomial.
Check the universal construction's algebra on it, not universality.
Run with python3 -B, without -O. Requires SymPy.
"""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod

from sympy import Matrix, Rational, diag, expand, eye, kronecker_product, symbols, zeros

q = Q(1, 2)
I = range(3)


def choi(x):
    a = x * x.T
    return diag(*(2 * a[i, i] + a[i - 1, i - 1] for i in I)) - a


def obstruction():
    # All principal minors of order two have nonnegative coefficients.
    x = Matrix(symbols("x0:3"))
    c = choi(x)
    for i, j in combinations(I, 2):
        minor = c[i, i] * c[j, j] - c[i, j] ** 2
        assert all(w > 0 for w in minor.as_poly(*x).coeffs())
    a, b, d = (z**2 for z in x)
    assert expand(c.det() - (a*a*b + b*b*d + d*d*a - 3*a*b*d)) == 0
    # Exhaust the Gram support, including the asymmetric n=2 case.
    for n in range(2, 10):
        pure = {(i,) * n for i in I}
        extra = {tuple((i - (h == j)) % 3 for j in range(n))
                 for i in I for h in range(1 if n == 2 else n)}
        support = pure | extra
        assert len(support) == 3 + (3 if n == 2 else 3*n)
        for i, j in combinations(I, 2):
            pairs = [(u, v) for u, v in combinations(sorted(support), 2)
                     if all({k, l} == {i, j} for k, l in zip(u, v))]
            assert pairs == [((i,) * n, (j,) * n)]
        gram = 2 * eye(3) - Matrix.ones(3)
        assert sum(gram) == -3


def angle(r):
    a, b = Q(0), Q(1)
    for _ in range(r):
        a, b = (3*a + 4*b) / 5, (3*b - 4*a) / 5
    assert a*a + b*b == 1
    return a, b


def direct(x):
    d = [prod(y[i] for y in x) for i in I]
    n = len(x)
    extra = [sum(prod(y[i - (j == h)]**2 for j, y in enumerate(x))
                 for i in I) for h in range(n)]
    base = 2 * sum(t**2 for t in d) - sum(d)**2
    for h, y in enumerate(x):
        z = Matrix([prod(v[i] for j, v in enumerate(x) if j != h) for i in I])
        assert (z.T * choi(Matrix(y)) * z)[0] == base + extra[h]
    return base + (extra[0] if n == 2 else sum(extra))


def phase_stream(counts):
    # The register keeps the sine and cosine amplitudes even when the
    # phase has zero rotations. Compress the actual 3 by 6 tensor.
    initial = Matrix([0, 0, 0, 1, 1, 1])
    k = zeros(3, 18)
    for i in I:
        k[i, 6*i+i] = 1
    wait, selected = [1]*3, [0]*3
    x = []
    for h, moves in enumerate(counts):
        r = eye(6)
        for i in I:
            s, c = angle(moves[i])
            r[i, i], r[i, i+3] = c, s
            r[i+3, i], r[i+3, i+3] = -s, c
        state = r * initial
        v = state[:3, :]
        x.append(list(v))
        if h == 0:
            acc = choi(v)
        else:
            a = kronecker_product(acc, state*state.T)
            acc = k * a * k.T
        for i in I:
            selected[i] = selected[i]*v[i]**2 + (wait[i]*v[i-1]**2 if h else 0)
            wait[i] *= v[i]**2
    got = sum(acc) + (sum(selected) if len(counts) >= 3 else 0)
    assert got == direct(x) and got >= 0
    return got


def phases():
    for i, j in product(range(12), repeat=2):
        a, b = angle(i)
        c, d = angle(j)
        assert angle(i+j) == (a*d+b*c, b*d-a*c)
    for n, t in product(range(2, 9), range(5)):
        phase_stream([[((i+1)*(j+t) + t) % 11 for i in I] for j in range(n)])


def polynomial(e, m, t, v):
    return (e + m - t)*v + t*t - (m + e)**2


def score(e, rows, n, start=2):
    s = Q(1, e+1)
    return q**len(rows) + sum((s*s*polynomial(e, m, t, v))**2 + q**t
                              + (q**(m+start) - q**n)**2 for m, t, v in rows)


def record_stream(e, rows, n, start=2):
    # P0=(e+m-t)v+t^2-(m+e)^2. Basis 1,m,t,v,m^2,t^2,mv,tv.
    # These updates freeze completed records and add outer products
    # before the future phase count is supplied.
    s = Rational(1, e+1)
    dec = Rational(1, 2)
    functional = Matrix([-(1-s)**2, -2*s*(1-s), 0, s*(1-s),
                         -s*s, s*s, s*s, -s*s])
    update = [eye(8) for _ in I]
    for i in I:
        update[i][i+1, 0] = 1
    for i in (0, 1):
        update[i][4+i, 0], update[i][4+i, 1+i] = 1, 2
        update[i][6+i, 3] = update[2][6+i, 1+i] = 1
    power, errors = zeros(8), zeros(2)
    floors, counter = 0, 1
    for row in rows:
        counter *= dec
        vec, pair, floor = eye(8)[:, 0], Matrix([dec**start, 1]), 1
        for i, size in enumerate(row):
            for _ in range(size):
                vec = update[i] * vec
                if i == 0:
                    pair[0] *= dec
                if i == 1:
                    floor *= dec
        assert (functional.T * vec)[0] == s**2 * polynomial(e, *row)
        power += vec * vec.T
        errors += pair * pair.T
        floors += floor
    for _ in range(n):
        errors = diag(1, dec) * errors * diag(1, dec)
    diff = Matrix([1, -1])
    got = counter + floors + (functional.T*power*functional + diff.T*errors*diff)[0]
    assert got == score(e, rows, n, start)
    return got


def records():
    # On this toy family take v=0 to test correct records with t=e+m.
    for start, e, i in product((1, 2), range(3), range(3)):
        n = i+start
        t = i+e
        data = [(i, t, 0)] * t
        assert record_stream(e, data, n, start) == (1+t)*q**t
        record_stream(e, data + [(2, 1, 3), (3, 5, 6)], n, start)
    # The polynomial also has an unbounded-witness branch v=m+e+t.
    # Check the charge implication with an arbitrary test bound T.
    for m, e, t, v, n in product(range(4), range(4), range(8), range(9), range(2, 6)):
        T = 3
        if m+2 != n or polynomial(e, m, t, v) or t <= T:
            gamma = min(Q(1, (e+1)**4), q**T, (1-q)**2 * q**(2*n))
            assert score(e, [(m, t, v)], n) - q >= gamma
    for b in range(1, 100):
        t = 1
        while (1+t) * q**t > q**b:
            t += 1
        assert all((1+j) * q**j <= q**b for j in range(t, t+6))
        assert t * q**(t-1) > q**b


def cuts():
    # Slots can be empty and cuts can coincide. The witness condition
    # includes the leading start and the terminal field delimiter.
    rows = [(0, 2, 1), (2, 1, 1), (1, 0, 0), (1, 1, 2)]
    word = ""
    records, phases = [], []
    for row in rows:
        lo = len(word)
        word += "B" + "".join("H"*t + "S" for t in row)
        records.append((lo, len(word)))
    word += "V"
    for m in (1, 3, 0):
        lo = len(word)
        word += "A" + "G"*m
        phases.append((lo, len(word)))
    word += "C"
    count = 0
    for k in range(1, 5):
        for boundaries in combinations_with_replacement(range(len(word)+1), k-1):
            ends = (0,) + boundaries + (len(word),)
            def whole(interval):
                lo, hi = interval
                return any(a <= lo and hi <= b for a, b in zip(ends, ends[1:]))
            r = [i for i, interval in enumerate(records) if whole(interval)]
            p = [i for i, interval in enumerate(phases) if whole(interval)]
            assert len(r) >= len(records) - k + 1
            assert len(p) >= len(phases) - k + 1
            for i, (lo, hi) in enumerate(records):
                parts = [word[max(lo, a):min(hi, b)]
                         for a, b in zip(ends, ends[1:])]
                fields = [0, 0, 0]
                index = 0
                for part in parts:
                    for chunk in part:
                        if chunk == "H":
                            fields[index] += 1
                        if chunk == "S":
                            index += 1
                assert tuple(fields) == rows[i]
            count += 1
    return count


def reset():
    # Nonorthogonal basis of three diagonal density matrices.
    y = Matrix([[3, 0, 0], [1, 4, 0], [0, 0, 4]]) / 4
    mass = Matrix([[1, 1, 1]])
    b, M = Rational(101, 100), 32
    avg = y*Matrix.ones(3, 1)/3
    f = Rational(1, 20)
    ordinary = [diag(1, b, 1), y[:, 0]*mass,
                Matrix([[0, 0, 0], [f, 1, 0], [1-f, 0, 1]])]
    g = Matrix.ones(3, 3)/3 - y.inv()*sum(ordinary, zeros(3))/M
    assert min(g) >= Rational(1, 6)
    extra = y*g/(M-len(ordinary))
    maps = [a/M for a in ordinary] + [extra]
    total = sum(maps[:-1], zeros(3)) + (M-len(ordinary))*extra
    assert total == avg * mass and total*avg == avg
    assert all(1 - (b-1)/(M-len(ordinary)) <= v <= b
               for a in maps for v in M*mass*a)
    for a, c in product(maps, repeat=2):
        assert mass*c*total*a*avg == (mass*c*avg)*(mass*a*avg)


if __name__ == "__main__":
    obstruction()
    phases()
    records()
    count = cuts()
    reset()
    print("PASS: determinant, Gram support, phase compression, record "
          f"accumulation, charges, {count} boundary patterns and reset.")
