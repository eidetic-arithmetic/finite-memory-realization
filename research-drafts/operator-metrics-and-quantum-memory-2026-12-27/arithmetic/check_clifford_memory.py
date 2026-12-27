"""Exact tests for clifford-memory.tex. All entries lie in Q(i)."""
from itertools import combinations
from math import comb
from collections import Counter

from sympy import I, Matrix, Rational as Q, diag, eye, kronecker_product, zeros
from sympy import expand


def kron(*args):
    return kronecker_product(*args)


def check_frequencies():
    # x = log(q), w = 2 log(m), paired frequencies +/-x.
    cases = 0
    for m in range(2, 26):
        u = Q(2*m, m*m-1)
        coth = Q(m*m+1, m*m-1)
        baseline = 1/(u*coth)
        for a, b in [(1, 1), (9, 1), (25, 49), (9**4, 5),
                     (17, 29), (13, 121), (2, 3)]:
            q = Q(a, b)
            s2 = 4*q/(1+q)**2
            paired = ((m*m-q)/(m*m+q) + (m*m*q-1)/(m*m*q+1))/2
            ratio = 1/((u*u+s2)*baseline)
            assert paired == coth-u*ratio
            cases += 1
    return cases


def solve_sylvester(a, b, x):
    # B Y + x Y A = A. Row-major vectorization.
    n = a.rows
    operator = kron(b, eye(n)) + x*kron(eye(n), a.T)
    y = (operator.inv()*a.reshape(n*n, 1)).reshape(n, n)
    assert b*y+x*y*a == a
    return y


def check_compression():
    first = Matrix([[1, 2, 0], [3, 0, 1], [1, -1, 1]])
    second = Matrix([[2, 0, 0], [2, 2, 4], [1, 1, 3]])
    a = first*first.T
    a /= a.trace()
    b = second*second.T
    b = (a + b/b.trace())/2
    cases = 0
    for v in [Matrix([1, 0, 0]), Matrix([2, 3, -1]), Matrix([1, 1, 3])]:
        u = eye(3)-2*v*v.T/v.dot(v)
        assert u*u == eye(3)
        a0, b0 = (a+u*a*u)/2, (b+u*b*u)/2
        for x in [Q(1, 101), Q(2, 7), Q(1), Q(9, 5), Q(81)]:
            y = solve_sylvester(a, b, x)
            y0 = solve_sylvester(a0, b0, x)
            assert y0*u == u*y0
            d = y-y0
            excess = (a*y).trace() - (a0*y0).trace()
            assert excess == (d.T*b*d+x*a*d.T*d).trace() > 0
            cases += 1
    return cases


def check_two_sites():
    v = Matrix([[0, 0, 3, 4], [0, 0, -4, 3],
                [3, -4, 0, 0], [4, 3, 0, 0]])/5
    p = diag(1, 1, -1, -1)
    assert v*v == eye(4)
    assert p*v + v*p == zeros(4)
    levels = [0, 1, 4, 6]
    r = diag(*(9**j for j in levels))
    r /= r.trace()
    a = kron(r, r)
    z = kron(v, eye(4))-kron(p, v)
    for t in range(4):
        # Modular time pi*t/(2 log(9)).
        phases = diag(*(I**(t*j) for j in levels))
        vt = phases*v*phases.H
        m = kron(vt, eye(4))+kron(p, vt)
        h = vt*v+v*vt
        ac = (m*z+z*m)/2
        assert ac == (kron(h, eye(4))-kron(eye(4), h))/2
        variance = (r*h*h).trace() - (r*h).trace()**2
        assert expand(2*(a*ac*ac).trace() - variance) == 0
    return 4


def check_words():
    x = Matrix([[0, 1], [1, 0]])
    y = Matrix([[0, -I], [I, 0]])
    z = diag(1, -1)
    ops = [kron(*([z]*j+[m]+[eye(2)]*(3-j)))
           for j in range(4) for m in [x, y]]
    n = len(ops)
    v = Matrix([j % 3 + I*((j*j+1) % 5) for j in range(16)])
    norm = expand((v.H*v)[0])
    words = {0: eye(16)}
    for i, op in enumerate(ops):
        words.update({s | (1 << i): w*op for s, w in words.items()})
    vectors = {s: w*v for s, w in words.items()}
    values = {s: expand((v.H*vec)[0])/norm for s, vec in vectors.items()}
    for s, value in values.items():
        k = s.bit_count()
        assert value.conjugate() == (-1)**(k*(k-1)//2)*value
    for r in [Q(1, 8), Q(3, 7), Q(1)]:
        # Expand the two-copy expectation directly from monomials.
        total = expand(sum((I*r)**s.bit_count()*a*a for s, a in values.items()))
        expected = sum(r**s.bit_count()*abs(a)**2
                       for s, a in values.items() if s.bit_count() % 2 == 0)
        assert total.as_real_imag()[0] == expected
        assert abs(total)**2 <= (1+r*r)**n
    cases = 0
    for k in range(1, n//2+1):
        differences = Counter()
        masks = [sum(1 << j for j in inds) for inds in combinations(range(n), k)]
        for s in masks:
            for t in masks:
                dif = s ^ t
                a = expand((vectors[s].H*vectors[t])[0])/norm
                assert a == values[dif] or a == -values[dif]
                differences[dif] += 1
                cases += 1
        for mask, count in differences.items():
            l = mask.bit_count()//2
            assert count == comb(2*l, l)*comb(n-2*l, k-l)
    return len(words), cases


if __name__ == "__main__":
    print("frequency pairs", check_frequencies())
    print("resolvent defects", check_compression())
    print("two-site relations", check_two_sites())
    print("signed words and Gram entries", check_words())
