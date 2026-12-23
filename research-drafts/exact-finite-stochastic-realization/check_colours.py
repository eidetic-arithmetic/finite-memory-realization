"""§25. Exact finite checks for the 3,7,11 example, including all
connected affirmative experiments up to the stated numbers of drawings.
No numerical choice of the cubic root is needed.
"""
from itertools import product
from functools import reduce, lru_cache
from operator import mul
from sympy import Poly, QQ, symbols, sqrt, diag, Matrix

T = symbols("T")
K = QQ.algebraic_field(sqrt(2))
rt, zero, one = K.unit, K.zero, K.one
third, eps = one / 3, one / 20
A, B = rt*2/7, rt*8/7
assert A*A + B*B*3 == 8*one
M = [B*2/3, A*2/3, -B*2, -A*2]
J = range(3)
colours = list(product(J, repeat=3))


def fields():
    p = Poly(T*T + 3*(T*T-T)**2 - 2, T)
    assert p.is_irreducible and p.eval(1) < 0 < p.eval(2)
    assert all(c % 2 == 0 for c in p.all_coeffs()[1:])
    assert p.TC() % 4 != 0
    m = Poly(T**3 + T**2 + T - 2, T, modulus=5)
    assert m.is_irreducible
    assert p.set_modulus(5) == -2*m*Poly(T+2, T, modulus=5)
    X, Y = T, 4/(7*(4*T*T-1))
    q = Poly(28*T**3-21*T-1, T)
    r = Poly(T**3+21*T**2-28, T)
    assert q.is_irreducible and q.all_coeffs()[::-1] == [-c for c in r.all_coeffs()]
    assert r.TC() % 7 == 0 and r.TC() % 49 != 0
    for identity in (X*X+3*Y*Y-1, 7*X*(X*X-9*Y*Y)-1, 21*Y*(X*X-Y*Y)-4):
        a, b = identity.cancel().as_numer_denom()
        assert Poly(a, T).rem(q).is_zero and not Poly(b, T).rem(q).is_zero
    x, y, s, t = symbols("x y s t")
    v = [Matrix([x+y, -x+y, -2*y]), Matrix([x-3*y, x+3*y, -2*x])]
    assert (Matrix.hstack(*v).T * Matrix.hstack(*v)).applyfunc(
        lambda z: z.expand()) == (x*x+3*y*y)*diag(2, 6)
    a, b = x*(x*x-9*y*y), 3*y*(x*x-y*y)
    p = sum((s*v[0][i]+t*v[1][i])**3 for i in J)/3
    assert (p - 2*b*(s**3-9*s*t*t)/3 - 2*a*(s*s*t-t**3)).expand() == 0
    assert (p.diff(s, 2) + p.diff(t, 2)/3).expand() == 0


def positive(z):
    # z = a*sqrt(2) + b. Test without floating-point conversion.
    a, b = ([0, 0]+z.to_list())[-2:]
    if not a or not b:
        return a+b > 0
    if a*b > 0:
        return b > 0
    return (2*a*a > b*b) == (a > 0)


# Coordinates in the basis 1, v_1, v_2. The zeroth entry is the mean.
unit = (one, zero, zero)
g = (4, 12)
h = ((third, -eps, -eps), (third, eps, zero), (third, zero, eps))


def multiply(u, v):
    a = u[0]*v[0] + sum(u[i+1]*v[i+1]*g[i]/3 for i in range(2))
    rest = [u[0]*v[k+1]+u[k+1]*v[0] + sum(
        u[i+1]*v[j+1]*M[i+j+k]*3/g[k] for i,j in product(range(2),repeat=2))
        for k in range(2)]
    return (a, *rest)


@lru_cache(None)
def monomial(word):
    return reduce(multiply, (h[i] for i in word), unit)


def rotated_tables():
    # A K-point close to the intended one, with 7*sqrt(2)/26 as ordinate.
    x, y = rt*23/26, rt*7/26
    assert x*x+y*y*3 == 2*one
    p = (x+y, -x+y, -y*2)
    q = (x-y*3, x+y*3, -x*2)
    assert sum(p) == sum(q) == zero
    assert sum(z*z for z in p) == one*4 and sum(z*z for z in q) == one*12
    assert sum(a*b for a,b in zip(p,q)) == zero

    def rotate(z):
        return tuple(z[0]+z[1]*p[i]+z[2]*q[i] for i in J)

    hh = [rotate(w) for w in h]
    five, four, three = {}, {}, {}
    for w in colours:
        v = monomial(w)
        five[w] = rotate(v)
        t = tuple(reduce(mul,(hh[j][i] for j in w)) for i in J)
        three[w] = t
        four[w] = (v[0]*3-t[1]-t[2], t[1], t[2])
        for table in (three,four,five):
            assert all(positive(z) and positive(one-z) for z in table[w])
    for a,b,i in product(J,repeat=3):
        assert sum(four[a,b,c][i] for c in J) == hh[a][i]*hh[b][i]
    return three, four, five


def seven_rational():
    table = {}
    vectors = [(4,6,1),(-4,6,1),(0,-2,6)]
    for w in colours:
        red = zero
        for a,b,n in vectors:
            h0 = (third-eps*(a+b), third+eps*a, third+eps*b)
            # Here both tests use independent comparison randomness,
            # not an actual mark in {0,1,2}. Only moments with labels
            # 1 and 2 are needed. Index 0 is formal complementation.
            red += reduce(mul, (h0[j] for j in w))*n/8
        table[w] = (red, third**3, third**3)
    return table


def check_components(table, limit):
    for i in J:
        assert sum(table[w][i] for w in colours) == one

    @lru_cache(None)
    def conditional(w):
        return tuple(sum(table[w+tail][i] for tail in product(J,repeat=3-len(w)))
                     for i in J)

    # The unoccupied vertices contribute one at a fixed colour. Dropping
    # them only makes an experiment cheaper. With one occupied vertex,
    # any unused ports can be discarded. With several, each must have a
    # port left for a link. Allow more configurations than necessary.
    count = 0
    for n in range(1, limit//2+1):
        for ns in product(range(1,4 if n == 1 else 3),repeat=n):
            if n+sum(ns) > limit:
                continue
            for labels in product((1,2), repeat=sum(ns)):
                by_colour = [one]*3
                k = 0
                for length in ns:
                    v = conditional(labels[k:k+length])
                    by_colour = [a*b for a,b in zip(by_colour,v)]
                    k += length
                assert sum(by_colour)/3 == monomial(labels)[0], (ns, labels)
                count += 1
    if limit >= 4:
        blocks = ((1,1),(1,)) if limit == 4 else ((1,),(1,),(1,))
        value = sum(reduce(mul, (conditional(w)[i] for w in blocks)) for i in J)/3
        discrepancy = (value - monomial((1,1,1))[0])/(3**(len(blocks)-1))
        assert discrepancy != zero
        print(f"{limit} calls, next test signed error", K.to_sympy(discrepancy))
    return count


if __name__ == "__main__":
    fields()
    counts = [check_components(seven_rational(), 3)]
    counts.extend(check_components(t,n) for n,t in enumerate(rotated_tables(),3))
    print("Field, cubics, simultaneous mark probabilities and component tests OK", counts)
