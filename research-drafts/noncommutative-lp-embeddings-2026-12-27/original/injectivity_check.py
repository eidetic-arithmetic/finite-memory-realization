"""Finite exact checks for injectivity.tex. Requires SymPy.

Weights at p=4 are given by their fourth roots before normalization.
The common normalization cancels in the two Gram recursions.
"""
from fractions import Fraction as Q
from itertools import product

from sympy import Matrix, Rational, diag, eye, kronecker_product as kron, zeros


def unit(i, j, n=3):
    m = zeros(n)
    m[i, j] = 1
    return m


def block(x, i, j):
    return x[3*i:3*i+3, 3*j:3*j+3]


r = (1, 2, 3)
Hroot = diag(6, 3, 2)
D = diag(*r)
mass = sum(t**4 for t in r)
rhoH = kron(D**4, Hroot**4)
u = diag(-1, 1, -1)
# The three coordinates (j,j) have equal product weights.
h = Matrix([int(i in (0, 4, 8)) for i in range(9)])
U = eye(9)-Rational(2, 3)*h*h.T
V = diag(u, eye(3), eye(3))*U
letters = [U, V, U.T, V.T]
for g in letters:
    assert g.T*g == eye(9)
    assert g*rhoH == rhoH*g
    for i, j in product(range(3), repeat=2):
        v = block(g, i, j)
        assert r[i]*Hroot*v == r[j]*v*Hroot

# A two-sided isometry between scalar matrix spaces, preserving
# all the matrix norms and the two Gram identities.
left = Matrix([[3, 0, -4], [0, 5, 0], [4, 0, 3]])/5
right = Matrix([[1, 0, 0], [0, 5, -12], [0, 12, 5]])*diag(1, Rational(1, 13),
                                                          Rational(1, 13))


def embed(x):
    return left*x*right


x = Matrix([[1, 4, 3], [2, 0, 1], [-1, 0, 2]])
y = x.T+unit(1, 0)
for g in letters:
    left_gram = zeros(3)
    right_gram = zeros(3)
    for i, j in product(range(3), repeat=2):
        a = block(g, i, j)
        right_gram += r[j]**4*embed(a*x).T*embed(a*y)
        left_gram += r[i]**4*embed(x*a)*embed(y*a).T
    assert right_gram == mass*embed(x).T*embed(y)
    assert left_gram == mass*embed(x)*embed(y).T


def insert(g, pos):
    out = zeros(27)
    for i, j in product(range(3), repeat=2):
        m = unit(i, j)
        out += kron(*([m, eye(3)] if pos == 0 else [eye(3), m]), block(g, i, j))
    return out


def amp(x, n):
    return kron(eye(n), left)*x*kron(eye(n), right)


def moment4(a):
    return ((a.T*a)**2).trace()


def weighted_partial_trace(a):
    # 3 x 3 x 3 -> 3 x 3, retaining factors 0 and 2
    z = zeros(9)
    for i in range(3):
        indices = [9*j+3*i+k for j, k in product(range(3), repeat=2)]
        z += r[i]**2*a.extract(indices, indices)
    return z/mass


for g, t in product(letters, repeat=2):
    W = insert(g, 0)*insert(t, 1)
    assert W*kron(D, D, Hroot) == kron(D, D, Hroot)*W
    X, Y = kron(D, D, x), kron(D, D, y)
    Rx, Ry = amp(X*W, 9), amp(Y*W, 9)
    assert Rx*Ry.T == kron(D**2, D**2, embed(x)*embed(y).T)
    assert weighted_partial_trace(Rx*Ry.T) == kron(D**2, embed(x)*embed(y).T)
    gram = Rx.T*Ry-Ry.T*Rx
    small = embed(x).T*embed(y)-embed(y).T*embed(x)
    assert (gram.T*gram).trace() == mass**2*(small.T*small).trace()
    assert moment4(amp(W*X, 9)) == mass**2*moment4(x)

# The full four-letter cancellation with nonzero modular degrees.
# Here the first two rows carry weights 1, 2 in fourth roots.
def test(z):
    return z+z.T*2


def four(i, j):
    # The two probes map their input coordinates to row block i, j.
    # Both target vectors have fourth-root product weight six.
    # If i==j use orthogonal classical input directions by choosing
    # a two-dimensional rational rotation of their common output.
    v0 = eye(12)
    a0, b0 = 3*i+i, 3*j+j
    u0, v1 = 8, 11
    if i == j:
        h0 = Matrix([int(k in (a0, u0, v1)) for k in range(12)])
        v0 -= Rational(2, 3)*h0*h0.T
    else:
        for aa, bb in [(a0, u0), (b0, v1)]:
            v0[aa, aa] = v0[bb, bb] = Rational(4, 5)
            v0[aa, bb] = Rational(3, 5)
            v0[bb, aa] = -Rational(3, 5)
    # A homogeneous off-diagonal contraction between the first two blocks.
    mixed = eye(6)
    mixed[0, 0] = mixed[4, 4] = Rational(12, 13)
    mixed[0, 4] = Rational(5, 13)
    mixed[4, 0] = -Rational(5, 13)
    weights = diag(1, 2, 3, 3)
    root = kron(weights, Hroot)
    v2 = diag(mixed, eye(6))*v0
    for z in (v0, v2):
        assert z*z.T == eye(12)
        assert root*z == z*root

    def probe(z):
        return sum((test(block(z, l, 2)*x).T*test(block(z, l, 3)*y)
                    for l in range(4)), zeros(3))

    aa, bb = block(v0, i, 2), block(v0, j, 3)
    assert aa != zeros(3) and bb != zeros(3)
    delta = sum((test(block(mixed, l, i)*aa*x).T*test(block(mixed, l, j)*bb*y)
                 for l in range(2)), zeros(3))
    if i == j:
        delta -= test(aa*x).T*test(bb*y)
    assert probe(v2)-probe(v0) == delta
    assert delta != zeros(3)
    assert 2*block(mixed, 0, 1)*Hroot == Hroot*block(mixed, 0, 1)


for i, j in product(range(2), repeat=2):
    four(i, j)

# The modular identity pi(a) X X* = X X* pi(sigma_{2i/p} a)
# for X=S(H^{1/p}), in the two-sided isometry model.
X = embed(Hroot)
for i, j in product(range(3), repeat=2):
    a = unit(i, j)
    pi = lambda z: left*z*left.T
    sig = lambda z: right.T*z*right
    assert pi(a)*X == X*sig(Hroot**-1*a*Hroot)
    assert pi(a)*X*X.T == X*X.T*pi(Hroot**-2*a*Hroot**2)

for p in [Q(2001, 1000), Q(5, 2), Q(3), Q(4), Q(13, 3), Q(100)]:
    q = p/2
    delta = min(Q(1, 2), (1-1/q)/(1-1/p))
    steps = 2-delta
    total_gap = 1+(steps-2)/p
    assert 1 < steps < 2 and total_gap-steps < 0
    assert total_gap-steps+max(0, 2/q-1) < 0
print('4 weighted letters, 16 two-letter products, 4 mixed blocks, 9 modular identities '
      'and 6 strict exponent checks OK')
