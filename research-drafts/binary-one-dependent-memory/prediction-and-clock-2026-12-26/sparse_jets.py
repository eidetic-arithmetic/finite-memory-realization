"""Exact Laurent, jet, Gram, and exterior-point checks for the sparse-SOS lemma."""

from itertools import permutations, product
from math import factorial

import sympy as s


z = s.symbols("z", nonzero=True)
P = (z + z**-1 - 3) / 2
W = s.expand(1 - P**2)


def D(poly):
    return s.expand(s.I * z * s.diff(poly, z))


def ring_mul(first, second):
    a, b = first
    c, d = second
    return s.expand(a*c + W*b*d), s.expand(a*d + b*c)


def recurrence(a1, a3, order):
    A, B = s.Integer(1), s.Integer(0)
    result = [(A, B)]
    for r in range(order):
        A, B = (
            s.expand(W*D(A) + (2*r*P*D(P) + s.I*a3*W)*A + s.I*a1*D(P)*W*B),
            s.expand(W*D(B) + ((2*r-1)*P*D(P) + s.I*a3*W)*B + s.I*a1*D(P)*A),
        )
        result.append((A, B))
    return result


def degree(poly):
    return max((abs(term.as_powers_dict().get(z, 0)) for term in s.Add.make_args(poly)),
               default=0) if poly != 0 else -1


def formal_mul(a, b, order):
    return [s.expand(sum(a[k]*b[j-k] for k in range(j+1))) for j in range(order+1)]


def binomial_series(x, exponent, order):
    # The constant coefficient is zero, so the binomial series truncates exactly.
    assert x[0] == 0
    power = [s.Integer(1), *([s.Integer(0)]*order)]
    result = power.copy()
    for j in range(1, order+1):
        power = formal_mul(power, x, order)
        coefficient = s.binomial(exponent, j)
        result = [s.expand(v+coefficient*y) for v, y in zip(result, power)]
    return result


def direct_jet(a1, a3, branch, order):
    # Independent formula: f(t) / f(0) = ((Q(t)+iP(t))/(Q(0)+iP(0)))^a1 * exp(i a3 t).
    p = [s.Rational((-1)**(j//2), factorial(j)) if j%2 == 0 else 0 for j in range(order+1)]
    p[0] -= s.Rational(3, 2)
    square = [-a for a in formal_mul(p, p, order)]
    square[0] += 1
    normalized = [q/square[0] for q in square]
    normalized[0] -= 1
    Q0 = branch*s.sqrt(3)/2
    q = [Q0*b for b in binomial_series(normalized, s.Rational(1, 2), order)]
    ratio = [s.expand((x+s.I*y)*(Q0-s.I*p[0])) for x,y in zip(q,p)]
    assert ratio[0] == 1
    ratio[0] = 0
    curve = binomial_series(ratio, a1, order)
    exponential = [(s.I*a3)**j / factorial(j) for j in range(order+1)]
    return formal_mul(curve, exponential, order)


def jets_and_wronskian():
    count = 0
    for a1, a3 in ((0, 0), (1, 0), (1, 1), (-3, 5), (4, -2), (13, -7)):
        polynomials = recurrence(a1, a3, 8)
        for branch in (-1, 1):
            computed = direct_jet(a1, a3, branch, 8)
            for r, (A, B) in enumerate(polynomials):
                assert degree(A) <= 2*r and degree(B) <= 2*r-1
                for part in (A, B):
                    for term in s.Add.make_args(part):
                        coefficient = s.expand(term / z**term.as_powers_dict().get(z, 0))
                        integer = coefficient*8**r
                        assert s.re(integer).is_Integer and s.im(integer).is_Integer
                expected = (A.subs(z, 1) + B.subs(z, 1)*branch*s.sqrt(3)/2) / s.Rational(3, 4)**r
                assert s.expand(computed[r]*factorial(r) - expected) == 0
                count += 1

    # These four even analytic functions have adapted orders 0,2,4,6.
    q = 4
    rows = [recurrence(a, 0, q-1) for a in range(q)]
    wronskian = (s.Integer(0), s.Integer(0))
    for permutation in permutations(range(q)):
        sign = (-1)**sum(permutation[i] > permutation[j]
                         for i in range(q) for j in range(i+1, q))
        term = (s.Integer(sign), s.Integer(0))
        for r, a in enumerate(permutation):
            term = ring_mul(term, rows[a][r])
        wronskian = tuple(s.expand(a+b) for a,b in zip(wronskian,term))
    A, B = wronskian
    assert degree(A) <= q*(q-1) and degree(B) <= q*(q-1)-1
    norm = s.expand(A**2 - B**2*W)
    assert norm != 0 and degree(norm) <= 2*q*(q-1)
    order = next(r for r in range(4*q*(q-1)+1) if s.diff(norm,z,r).subs(z,1) != 0)
    assert order == 12
    matrix = s.zeros(0, q)
    selected = []
    direct = [direct_jet(a,0,1,6) for a in range(q)]
    for r in range(7):
        row = s.Matrix([[series[r]*factorial(r) for series in direct]])
        candidate = matrix.col_join(row)
        if candidate.rank() > matrix.rows:
            selected.append(r)
            matrix = candidate
    assert selected == [0,2,4,6]
    print(f"{count} exact curved-arc jets verified; adapted Wronskian orders {selected}, norm order {order}.")


def coefficients(entries, gram):
    result = {}
    for i,j in product(range(len(entries)), repeat=2):
        v = tuple(a-b for a,b in zip(entries[i],entries[j]))
        result[v] = result.get(v, 0) + gram[i,j]
    return {v:c for v,c in result.items() if c != 0}


def check_clusters():
    points = [(i,j,0) for i,j in ((0,0),(4,0),(8,0),(100,0),(108,0),(1000,1),(1003,1))]
    gram = s.ones(len(points))
    blocks = [[i] for i in range(len(points))]
    def diff(i,j):
        return tuple(a-b for a,b in zip(points[i],points[j]))

    while True:
        interior = {diff(i,j) for block in blocks for i,j in product(block, repeat=2)}
        pair = next(((a,b) for a in range(len(blocks)) for b in range(a)
                     if any(diff(i,j) in interior or max(map(abs,diff(i,j))) <= 4
                            for i,j in product(blocks[a],blocks[b]))), None)
        if pair is None:
            break
        a,b = pair
        blocks[b].extend(blocks.pop(a))
    assert sorted(map(len, blocks)) == [2,2,3]
    owner = {i:b for b,block in enumerate(blocks) for i in block}
    restricted = gram.copy()
    for i,j in product(range(len(points)), repeat=2):
        if owner[i] != owner[j]:
            restricted[i,j] = 0
    before, after = coefficients(points,gram), coefficients(points,restricted)
    assert all(after.get(v,0) in (0,c) for v,c in before.items())
    assert all(after[v] == c for v,c in before.items() if max(map(abs,v)) <= 4)
    shifted = [diff(i,blocks[owner[i]][0]) for i in range(len(points))]
    unique = sorted(set(shifted))
    merge = s.Matrix([[int(u==v) for v in shifted] for u in unique])
    combined = merge*restricted*merge.T
    assert coefficients(unique,combined) == after
    assert len(unique) < len(points) and s.trace(combined) == s.trace(gram)
    print("Degree compression checked with a merge caused by a distant internal difference.")


def check_polynomial():
    X, Y, Z = s.symbols("X Y Z", real=True)
    sines = (X,Y,Z-s.Rational(3,2)-X-Y)
    cosines = s.symbols("c:3", real=True)
    h = X**2*Y**2 + X**2*Z**2 + Y**2*Z**2 + X*Y*Z/8
    support = [a for a in product(range(-2,3),repeat=3) if sum(map(abs,a))<=2]
    differences = {tuple(a-b for a,b in zip(u,v)) for u,v in product(support,repeat=2)}
    assert all(a in differences for a in product(range(-4,5),repeat=3) if sum(map(abs,a))<=4)

    parity_columns = []
    for a in support:
        trig = s.prod((c+s.I*y)**v if v >= 0 else (c-s.I*y)**(-v)
                      for c,y,v in zip(cosines,sines,a))
        column = {}
        for powers, coefficient in s.Poly(s.expand(trig),*cosines).terms():
            parity = tuple(j for j,v in enumerate(powers) if v%2)
            reduced = coefficient*s.prod((1-y*y)**(v//2) for y,v in zip(sines,powers))
            column[parity] = s.expand(column.get(parity,0)+reduced)
        parity_columns.append(column)
    parities = sorted(set().union(*parity_columns))
    axes = (X,Y,Z)
    rows = []
    for parity,axis in product(parities,axes):
        substitutions = {variable:0 for variable in axes if variable!=axis}
        restricted = [column.get(parity,s.Integer(0)).subs(substitutions) for column in parity_columns]
        rows.extend([s.Poly(f,axis).nth(r) for f in restricted] for r in range(3))
    kernel = s.Matrix(rows).nullspace()
    assert len(kernel) == 3
    functions = [
        {i:s.expand(sum(coefficient*column.get(i,0)
                         for coefficient,column in zip(vector,parity_columns))) for i in parities}
        for vector in kernel
    ]
    for f,g in product(functions,repeat=2):
        averaged = s.expand(sum(f[i]*g[i].conjugate()*s.prod(1-sines[j]**2 for j in i)
                                for i in parities))
        assert s.Poly(averaged,X,Y,Z).coeff_monomial(X*Y*Z) == 0
    assert s.Poly(h,X,Y,Z).coeff_monomial(X*Y*Z) == s.Rational(1,8)
    print(f"Exterior-point inconsistency checked on {len(support)} amplitudes with a 3D contact kernel.")


if __name__ == "__main__":
    jets_and_wronskian()
    check_clusters()
    check_polynomial()
