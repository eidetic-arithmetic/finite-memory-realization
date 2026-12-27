#!/usr/bin/env python3
"""Exact finite checks for critical-lower.tex (SymPy and rational arithmetic)."""
from fractions import Fraction as F
from itertools import combinations, product

from sympy import I, Matrix, Rational, eye, kronecker_product, sqrt, zeros


def at(position, p, n=3):
    return kronecker_product(*[p if i == position else eye(2) for i in range(n)])


def linear(cs, v):
    return sum((v[i]*c for i, c in enumerate(cs)), zeros(cs[0].rows))


def occupation_vacuum(cs, cols):
    """Orthogonal projector onto the common kernel of the annihilators."""
    operators = [linear(cs, cols[:, k]) for k in range(cols.cols)]
    ker = Matrix.vstack(*operators).nullspace()
    q = Matrix.hstack(*ker)
    return (q * (q.H*q).inv() * q.H).applyfunc(lambda x: x.expand())


def test_vacuum():
    x = Matrix([[0, 1], [1, 0]])
    y = Matrix([[0, -I], [I, 0]])
    z = Matrix([[1, 0], [0, -1]])
    cs, prefix = [], eye(8)
    for j in range(3):
        cs.extend([prefix*at(j, z), prefix*at(j, y)])
        prefix *= at(j, x)
    for i, j in product(range(6), repeat=2):
        assert cs[i]*cs[j]+cs[j]*cs[i] == (2 if i == j else 0)*eye(8)
    assert all(I*cs[2*j]*cs[2*j+1] == at(j, x) for j in range(3))
    assert all(I*cs[2*j+1]*cs[2*j+2] == at(j, z)*at(j+1, z)
               for j in range(2))
    shift = zeros(6)
    for i in range(5):
        shift[i, i+1] = 1
    shift[5, 0] = -1
    assert shift**6 == -eye(6)
    k = shift-shift.T
    # Singular values 1 and 2.  J=K/|K| by polynomial interpolation.
    assert (k**2+eye(6))*(k**2+4*eye(6)) == zeros(6)
    j = k*(7*eye(6)+k**2)/6
    assert j.T == -j and j**2 == -eye(6)
    pi = (eye(6)+I*j)/2
    assert pi*pi == pi and j*pi == -I*pi
    ham = sum((I*k[a,b]*cs[a]*cs[b] for a,b in combinations(range(6), 2)),
              zeros(8))
    assert ham == (sum((I*cs[a]*cs[a+1] for a in range(5)), zeros(8))
                   - I*cs[5]*cs[0])
    # Check the operator energy identity using the weighted Gram of projected modes.
    number = sum(((-k*j)[a,b] * linear(cs, pi[:, a]).H * linear(cs, pi[:, b])
                  for a, b in product(range(6), repeat=2)), zeros(8))
    assert (ham + number).applyfunc(lambda x: x.expand()) == 4*eye(8)
    pv = occupation_vacuum(cs, pi)
    assert pv.trace() == 1 and ham*pv == 4*pv
    for a, b in combinations(range(6), 2):
        assert (pv*I*cs[a]*cs[b]).trace().expand() == j[a,b]

    # Columns with zero sums per sublattice. Their annihilators are nonorthogonal.
    w = Matrix([1, 0, -1, 0, 0, 0])/sqrt(2)
    z = Matrix([0, 1, 0, -1, 0, 0])/sqrt(2)
    modes = Matrix.hstack(w, z)
    gram = modes.T*pi*modes
    assert gram.det() > 0 and gram[0,1] != 0
    inner = occupation_vacuum(cs, pi*modes)
    assert inner.trace() == 2
    assert (inner*pv-pv).applyfunc(lambda x: x.expand()) == zeros(8)
    outer_error = inner-pv
    assert (outer_error**2-outer_error).applyfunc(lambda x: x.expand()) == zeros(8)
    test = (eye(8)-I*linear(cs, w)*linear(cs, z))/2
    prob = (1-(w.T*j*z)[0])/2
    assert 0 < prob < Rational(1,2)
    # The entire error subspace obeys this identity, even in the direction
    # maximizing the rare event. The full space does admit probability one.
    for p in (inner, pv, outer_error):
        diff = p*test*p-prob*p
        assert diff.applyfunc(lambda x: x.expand()) == zeros(8)
    assert test**2 == test and test.trace() == 4
    print("three spins: antiperiodic energy, signed covariance, nested vacuum")
    print("inner test probability on the outer difference space:", prob)


def test_tilt():
    # Rational analogues of tanh and sech on one frequency.
    c, s = F(3,5), F(4,5)
    j = Matrix([[-I*c, s], [-s, I*c]])
    assert j.H == -j and j*j == -eye(2)
    # 8 copies of a pair, p=1/5. Conditional type k=3 gives a flat marginal.
    strings = list(product([0,1], repeat=8))
    probs = [F(1,5)**sum(x)*F(4,5)**(8-sum(x)) for x in strings]
    assert sum(probs) == 1
    subset = [p for x,p in zip(strings, probs) if sum(x) == 3]
    assert len(subset) == 56 and set(v/sum(subset) for v in subset) == {F(1,56)}
    print("exact type-filter probability:", sum(subset), "rank:", len(subset))


def test_two_cut():
    # Exhaust all empirical histograms of the three commuting outcomes.
    count = 0
    for m in range(2, 18):
        for nf in range(m+1):
            for nq in range(nf+1):
                counts = [m-nf, nf-nq, nq]
                for num in (0, 1, 3, 7):
                    rho = F(num, 7)
                    q, f = F(nq,m), F(nf,m)
                    delta = max(q-rho*f, 0)
                    val = F()
                    for i, j in product(range(3), repeat=2):
                        pairs = counts[i]*(counts[j]-int(i == j))
                        ni = (i == 2)+(j == 2)
                        fi = (i > 0)+(j > 0)
                        w = max(q-rho*f-(ni-rho*fi)/m, 0)
                        val += pairs*w*(int(ni == 2)-rho*rho*int(fi == 2))
                    val /= m*(m-1)
                    assert delta**3 <= val + F(6,m)
                    count += 1
    print("two-cut empirical lower inequalities:", count)


def test_measurement():
    # Ordered projections need not commute. Test the quadratic error bounds
    # of the near-instrument comparison including every permutation with repetition.
    vec = Matrix([F(3,5), F(4,5), 0])
    columns = [Matrix([1,2,3]), Matrix([4,-3,2]), Matrix([1,0,1])]
    projs = [eye(3)-col*col.T/col.dot(col) for col in columns]
    assert projs[0]*projs[1] != projs[1]*projs[0]
    for order in product(range(3), repeat=5):
        v = vec
        mass = 0
        for index in order:
            p = projs[index]
            v = p*v
            diff = vec-p*vec
            mass += diff.dot(diff)
        loss = 1-v.dot(v)
        err = (vec-v).dot(vec-v)
        assert (err+loss)**2 <= 4*mass*loss
        assert err+loss <= 4*mass
    # Matrix-unit correlations recover every entry of the weighted compression.
    lam = Matrix([F(3,5), F(4,5), 0])
    pur = sum((lam[i]*kronecker_product(eye(3)[:,i],eye(3)[:,i])
               for i in range(3)), zeros(9,1))
    for e in projs:
        pe = sum(lam[i]**2*e[i,i] for i in range(3))
        for i,k in product(range(3),repeat=2):
            unit = eye(3)[:,i]*eye(3)[k,:]
            corr = (pur.T*kronecker_product(e-pe*eye(3),unit)*pur)[0]
            assert corr == lam[i]*lam[k]*(e-pe*eye(3))[i,k]
    print("noncommuting projection telescopes and remote matrix-unit effects")


def test_exponent():
    from sympy import simplify, symbols
    s = symbols("s", positive=True)
    a = 1/(1+sqrt(48))
    h = 1/(12*a)
    c = (1+1/a)/24
    assert simplify((1-a)*(h-c)/a) == 2
    assert simplify(2/h-24/(1+sqrt(48))) == 0
    assert simplify((1-a)*(h-2*a/(1-a)-c)) == 0
    assert simplify((1-s/a)*h+s/a*(1-a)*c-((1-s)*h-2*s)) == 0
    print("sharp entropy interpolation at the critical order")


if __name__ == "__main__":
    test_vacuum()
    test_tilt()
    test_two_cut()
    test_measurement()
    test_exponent()
