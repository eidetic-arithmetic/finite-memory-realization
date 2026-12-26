"""Exact checks for pairs.tex. Run with leancap-run python3 -B."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
import sympy as sp


def tiles():
    a, b, c = [sp.eye(3)[:, j] for j in range(3)]
    v = [a, a-b, c, b-c, a+b+c]
    w = v[1:4]+v[:1]+v[4:]
    dets = [abs(sp.Matrix.hstack(*cols).det()) for cols in combinations(v, 3)]
    assert len(dets) == 10 and min(dets) == 1
    def projector(u):
        return (u * u.T)/(u.dot(u))
    defects = [sp.kronecker_product(projector(x), projector(y)) for x,y in zip(v,w)]
    assert all((x*y).is_zero_matrix for x,y in combinations(defects,2))
    P = sp.eye(9)-sum(defects, sp.zeros(9))
    assert P.T == P == P*P and P.trace() == 4
    for i in range(9):
        for j in range(9):
            assert P[i,j] == P[3*(j//3)+i%3,3*(i//3)+j%3]
            assert P[i,j] == P[3*(i//3)+j%3,3*(j//3)+i%3]
    assert all((Q * P).is_zero_matrix for Q in defects)
    print("Ten determinant magnitudes, complementary rank:", dets, P.rank())


def counts():
    tests = 0
    for n in range(2, 13):
        all_edges = list(combinations(range(n), 2))
        for edges in (all_edges, [(i,i+1) for i in range(0,n-1,2)]*3,
                      [e for j,e in enumerate(all_edges) for _ in range((j*j+2*j+3)%7)]):
            for m in range(2,n+1):
                total = sum(i in u and j in u for u in combinations(range(n),m)
                            for i,j in edges)
                assert F(total,comb(n,m)) == F(len(edges)*m*(m-1),n*(n-1))
                tests += 1
    print("Induced multigraph counts:", tests)


def score():
    X, Z = sp.Matrix([[0,1],[1,0]]), sp.diag(1,-1)
    effect = sp.eye(4)/4
    for T in (X,Z):
        for e in (-1,1):
            P = (sp.eye(2)+e*T)/2
            effect += sp.kronecker_product(P,P)/4
    assert effect == sp.eye(4)/2+sum((sp.kronecker_product(T,T)
                                      for T in (X,Z)),sp.zeros(4))/8
    x = sp.symbols("x", real=True, positive=True)
    v = sp.Matrix([1,0,0,x])
    assert sp.simplify(v.dot(effect*v)/(1+x*x)-sp.Rational(5,8)-x/(4+4*x*x)) == 0
    for J in range(1,101):
        threshold = (5*J+7)//8
        p = F(5,8)
        deriv = sum(comb(J,i)*p**i*(1-p)**(J-i)*(i/p-(J-i)/(1-p))
                    for i in range(threshold,J+1))
        assert deriv == J*comb(J-1,threshold-1)*p**(threshold-1)*(1-p)**(J-threshold)
    print("Two-qubit identity and 100 binomial derivatives.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    tiles()
    counts()
    score()
