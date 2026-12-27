"""Finite exact regression tests for schatten-audit.tex. No infinite search."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from sympy import Matrix, eye, zeros, diag, Rational


def shift(i, x, sign=1):
    ray, t = x
    if ray not in (0, i):
        return x
    t += sign
    return (i if t < 0 else 0, t)


def dilation(x, factor):
    return (x[0], x[1] * factor)


def ray_tests():
    points = [(0, F(j, 16)) for j in range(65)]
    points += [(i, F(-j, 16)) for i in (1, 2, 3) for j in range(1, 65)]
    origin = (0, F(0))
    neg = shift(1, origin, -1)
    assert neg != origin and shift(2, neg) == neg
    count = 0
    for i, j, k in permutations((1, 2, 3)):
        def quotient(x):
            return shift(i, shift(j, x), -1)
        assert quotient(origin) == origin
        for x in points:
            assert shift(i, shift(i, x), -1) == x
            assert quotient(shift(k, x)) == shift(k, quotient(x))
            assert dilation(shift(i, dilation(x, F(1, 2))), 2) == shift(i, shift(i, x))
            count += 1
    return count


def triangles():
    a = Matrix([[0, -1], [1, 0]])
    b = diag(1, -1)
    g = Matrix([[3, 4], [4, -3]]) / 5
    mats = [eye(2), a, b, g]
    count = 0
    for u, v, sign in product(mats, mats, (1, -1)):
        rows = {}
        for i, j in product((1, -1), repeat=2):
            w = Matrix.vstack(eye(2), i*u, j*v*u, i*j*eye(2))/2
            rows[(1, i, j, i*j)] = w*w.T
        assert sum(rows.values(), zeros(8)) == eye(8)
        involutions = []
        for i, j, z, twist in [(0, 1, u, 1), (1, 2, v, 1), (0, 2, sign*v*u, sign)]:
            reflection = sum((s[i]*s[j]*r for s, r in rows.items()), zeros(8))
            involutions.append(reflection)
            graph = zeros(8)
            graph[2*j:2*j+2, 2*i:2*i+2] = z
            graph += graph.T
            support = graph**2
            assert reflection*support == twist*graph
            for s, row in rows.items():
                assert (support-twist*s[i]*s[j]*graph)*row == zeros(8)
        assert involutions[1]*involutions[0] == involutions[2]
        count += 1
    return count


def matching():
    # Arbitrary nonuniform endpoint law and a finite sign-symmetric process.
    pi = [F(i, 15) for i in range(1, 6)]
    count = 0
    for g in product((-3, 0, 2), repeat=5):
        for s in (1, 2, 4):
            def greedy(v):
                capacity = pi.copy()
                oriented = {}
                for x, y in combinations(range(5), 2):
                    if y-x > s or abs(v[x]-v[y]) <= 1:
                        continue
                    w = min(capacity[x], capacity[y])
                    capacity[x] -= w
                    capacity[y] -= w
                    assert capacity[x] == 0 or capacity[y] == 0
                    if w:
                        oriented[(x,y) if v[x]>v[y] else (y,x)] = w
                assert sum(p for p,c in zip(pi,capacity) if c == 0) <= 2*sum(oriented.values())
                return oriented
            fwd, rev = greedy(g), greedy([-x for x in g])
            assert fwd == {(y,x): w for (x,y),w in rev.items()}
            def peak(x, l):
                return max(g[x]-g[y] for y in range(5) if abs(y-x) <= l*s)
            for x,y in fwd:
                for l in range(5):
                    assert peak(x,l+1) >= 1 + peak(y,l)
            count += 1
    return count


def compression():
    # Trace of two compressed projections versus the integrated target.
    f = Matrix([1, 2, 3, 4])
    h = Matrix([3, -2, 0, 1])
    a, b = [v*v.T/(v.T*v)[0] for v in (f,h)]
    count = 0
    for weights in permutations([0, 1, 2, 6]):
        sigma = diag(*[Rational(w, 9) for w in weights])
        mass = integral = prev = 0
        for t in sorted(set(sigma.diagonal())):
            cut = diag(*[int(bool(w >= t)) for w in sigma.diagonal()])
            mass += (t-prev)*cut.trace()
            integral += (t-prev)*(cut*a*b*cut).trace()
            for q in (a, b):
                lhs = cut*a*cut*q*cut - cut*a*q*cut
                rhs = (eye(4)-cut)*q*cut
                assert (lhs.T*lhs).trace() <= (rhs.T*rhs).trace()
            prev = t
        assert mass == 1 and integral == (sigma*a*b).trace()
        count += 1
    return count



def residual_ranks():
    """Isolated directions after nonzero scalar rescaling."""
    count = 0
    for m, n in product(range(2, 6), repeat=2):
        H, J = [], []
        def col(size, a, b, sign):
            v = zeros(size, 1)
            v[a], v[b] = 1, sign
            return v
        def outer(a, b):
            return (a*b.T).reshape(m*n, 1)
        for i, j in combinations(range(m), 2):
            for k, l in combinations(range(n), 2):
                H.append(outer(col(m,i,j,1), col(n,k,l,1)))
                J.append(outer(col(m,i,j,-1), col(n,k,l,-1)))
        if n >= 3:
            for i, j in combinations(range(m), 2):
                J.append(outer(col(m,i,j,-1), Matrix.ones(n,1)))
        if m >= 3:
            for k, l in combinations(range(n), 2):
                J.append(outer(Matrix.ones(m,1), col(n,k,l,-1)))
        if min(m,n) >= 3:
            J.append(Matrix.ones(m*n,1))
        target = (m-int(m==2))*(n-int(n==2))
        assert Matrix.hstack(*H).rank() == Matrix.hstack(*J).rank() == target
        count += 1
    return count


def compensation():
    """Two noncommuting binary measurements. First yes marginal is known."""
    from functools import lru_cache
    from sympy import sqrt
    unit, zero = eye(2), zeros(2)
    first = diag(1,0)
    second = Matrix([[16,12],[12,9]])/25
    both = [first, unit-first, second, unit-second]
    assert first*second != second*first
    def only(i):
        return [unit if i == j else zero for j in range(4)]
    @lru_cache(None)
    def length(a, b, f):
        return sqrt(a*a+2*b*b+f*f+2*abs(a*f-b*b))/2
    def table(c,d,out):
        b0, b1 = unit-out[0]-out[1], unit-out[2]-out[3]
        p = [c*unit,d*unit]+out+[b0,b1,c*b0,c*b1,c*out[0]]
        names = [zero,unit]+p+[unit-x for x in p]
        def dist(x,y):
            a,b,g,f = x-y
            assert b == g
            return length(a,b,f)
        return Matrix([dist(x,y) for x,y in combinations(names,2)])
    empty = [zero]*4
    def L(c,d,i):
        return table(c,d,only(i))-table(c,d,empty)
    interaction = (table(1,0,both)-table(1,0,both[:2]+empty[2:])
                   -table(1,0,empty[:2]+both[2:])+table(1,0,empty))
    assert any(interaction)
    half = Rational(1,2)
    z = [x.trace()/2 for x in both]
    lhs = table(1,1,both)
    linear = [L(1,1,i) for i in range(4)]
    alt = [L(1,0,i)+L(0,1,i)-L(0,0,i) for i in range(4)]
    count = 0
    for j in range(8):
        w = [half,half,Rational(j,7),1-Rational(j,7)]
        rhs = table(1,1,empty)+interaction
        for i in range(4):
            rhs += w[i]*linear[i]+(z[i]-w[i])*alt[i]
        assert lhs == rhs
        count += len(lhs)
    assert linear[0]-linear[1] != alt[0]-alt[1]  # cannot vary a marked marginal
    return count


if __name__ == "__main__":
    print("Dyadic ray cases:", ray_tests())
    print("Signed triangles:", triangles())
    print("Matching and chaining cases:", matching())
    print("Spectral compression cases:", compression())
    print("Residual rank pairs:", residual_ranks())
    print("Noncommuting distance corrections:", compensation())

