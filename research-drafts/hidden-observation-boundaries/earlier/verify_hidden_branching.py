"""Finite exact checks for A Finite Receiver for Hidden Branching (SymPy)."""
from itertools import product
from sympy import Matrix, Rational as Q, symbols, simplify, groebner, eye, ones

def multiply(word):
    result = eye(2)
    for letter in word:
        result = result * letter
    return result

def posterior(prior, matrix, final_column):
    masses = prior.multiply_elementwise(matrix * final_column)
    return masses / sum(masses)

def examples():
    A = Matrix([[4,2],[1,3]])/8
    B = Matrix([[2,1],[2,3]])/8
    C = Matrix([[1,1],[3,3]])/8
    fair, biased = Matrix([1,1])/2, Matrix([3,1])/4
    column = ones(2,1)
    assert A*B != B*A and C.rank() == 1
    assert posterior(fair,A*B,column)[0] == Q(11,20)
    assert posterior(fair,B*A,column)[0] == Q(2,5)
    for k in range(5):
        for word in product([A,B,C],repeat=k):
            m = multiply(word)
            assert (fair.T*m*column)[0] == Q(5,8)**word.count(A)*Q(1,2)**(k-word.count(A))
    for k in range(18):
        x = Q(2,5)**k
        assert posterior(biased,A**k,column)[0] == (1-x/4)/(Q(7,6)-x/6)
    for n in range(1,8):
        hankel = Matrix(n,n,lambda i,j: posterior(biased,A**(i+j),column)[0])
        assert hankel.rank() == n
    U = Matrix([[1,1],[0,2]])/2
    for k in range(15):
        x = Q(1,2)**k
        assert posterior(fair,U**k,Matrix([1,0]))[0] == 1
        assert posterior(fair,U**k,Matrix([0,1]))[0] == (1-x)/(2-x)

def projections():
    x,y = symbols('x y')
    # The irreducible hyperbola projects densely onto both factors.
    assert not [p for p in groebner([x*y-7],y,x,order='lex').polys if y not in p.as_expr().free_symbols]
    assert not [p for p in groebner([x*y-7],x,y,order='lex').polys if x not in p.as_expr().free_symbols]
    # After cancellation the remaining poles lie in single-factor fibers.
    f = (x*y-7)*(x+y)/((x-1)*(y+2)*(x*y-7))
    assert simplify(f*(x-1)*(y+2) - (x+y)) == 0

if __name__ == '__main__':
    examples()
    projections()
    print('Ordered posteriors, 121 word likelihoods, finite Hankel ranks, sparse resets and eliminations passed.')
