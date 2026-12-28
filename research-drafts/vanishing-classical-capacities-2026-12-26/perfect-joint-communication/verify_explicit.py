"""Gaussian rational certificates for the two minimum-input constructions.

Uses only Python 3.10+ standard library. The complex and residue-field
checks have different purposes. See Section 10 of Sharp-Communication.tex.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product

from verify_minima import Poly, D, u, v, w, R1, R2, coords, transpose, eye, rank


if not __debug__:
    raise RuntimeError("Run with assertions enabled")


@dataclass(frozen=True, eq=False)
class G:
    re: F
    im: F = F(0)

    def __init__(self, re, im=0):
        object.__setattr__(self, "re", F(re))
        object.__setattr__(self, "im", F(im))

    def __bool__(self):
        return bool(self.re or self.im)

    def __eq__(self, z):
        z = gauss(z)
        return self.re == z.re and self.im == z.im

    def __neg__(self):
        return G(-self.re, -self.im)

    def __add__(self, z):
        z = gauss(z)
        return G(self.re+z.re, self.im+z.im)

    __radd__ = __add__

    def __sub__(self, z):
        return self+(-z)

    def __rsub__(self, z):
        return (-self)+z

    def __mul__(self, z):
        z = gauss(z)
        return G(self.re*z.re-self.im*z.im, self.re*z.im+self.im*z.re)

    __rmul__ = __mul__

    def __truediv__(self, z):
        z = gauss(z)
        s = z.re**2+z.im**2
        return self*G(z.re/s, -z.im/s)

    def bar(self):
        return G(self.re, -self.im)

    def size(self):
        return abs(self.re)+abs(self.im)

    def red(self, mod, root):
        x = self.re+root*self.im
        return x.numerator*pow(x.denominator, -1, mod) % mod


def gauss(z):
    return z if isinstance(z, G) else G(z)


def adj(A, n):
    return [gauss(z).bar() for z in transpose(A, n)]


def echelon(rows):
    """Return a reduced echelon basis indexed by its pivot columns."""
    base = {}
    for A in rows:
        row = list(map(gauss, A))
        for i, p in base.items():
            if row[i]:
                row = [a-row[i]*b for a, b in zip(row, p)]
        if not any(row):
            continue
        i = next(j for j, z in enumerate(row) if z)
        row = [a/row[i] for a in row]
        for j, p in list(base.items()):
            if p[i]:
                base[j] = [b-p[i]*a for a, b in zip(row, p)]
        base[i] = row
    for i, p in base.items():
        assert all(p[j] == int(i == j) for j in base)
    return base


def modrank(A, p):
    base = {}
    for R in A:
        v0 = [a % p for a in R]
        for k in range(len(v0)):
            z = v0[k]
            if not z:
                continue
            if k not in base:
                base[k] = [a*pow(z, -1, p) % p for a in v0]
                break
            v0 = [(a-z*b) % p for a, b in zip(v0, base[k])]
    return len(base)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def toeplitz(n):
    return [[int(i-j == k) for i, j in product(range(n), repeat=2)]
            for k in range(1-n, n)]


def classical():
    def unit(i, j):
        return [int(4*i+j == k) for k in range(16)]

    def comb(*terms):
        return [sum(c*M[k] for c, M in terms) for k in range(16)]

    h = comb((1, unit(0, 1)), (1, unit(1, 2)), (-5, unit(2, 3)))
    k = comb((-5, unit(0, 3)), (6, unit(1, 2)), (6, unit(2, 3)))
    a = comb((1, unit(0, 2)), (1, unit(1, 3)))
    b = comb(*[(1 if i < 2 else -1, unit(i, i)) for i in range(4)])
    S = [eye(4), b, a, h, k]+[transpose(x, 4) for x in [a, h, k]]
    assert rank(S) == 8 == rank(S+[transpose(x, 4) for x in S])
    assert modrank(S, 3) == modrank(S+toeplitz(4), 3) == 8
    SZ = [[x*(-1)**i for i, x in enumerate(row)] for row in S]
    assert rank(SZ) == rank(SZ+[transpose(x, 4) for x in SZ]) == 8
    assert all(dot(A, eye(4)) == 0 for A in SZ)
    assert modrank(SZ, 5) == 8
    assert all(dot(A, B) % 5 == 0 for A in SZ for B in toeplitz(4))
    print("4 by 4, ordinary and signed Toeplitz tests passed modulo 3 and 5.")


def const(z):
    return Poly({(0, 0): z}) if z else Poly()


def system(N):
    """Interpolate the adjoint-fixed, left and divided right witnesses."""
    a, b = G(338, 169)/N, G(85, 35)/N
    a0, b0 = a.bar(), b.bar()
    assert [z.red(5, 2) for z in (a, a0, b, b0)] == [1, 0, 0, 0]
    assert [z.red(169, 99) for z in (a, a0, b, b0)] == [0, 0, 1, 0]
    t = 1-a-b-a0-b0
    f = const(t)*v*v+const(a+b)*u*v-const(a0+b0)*w*v
    f += const(a+13*b)*w*w+const(a0+13*b0)*u*u
    B = const(t)*(u*w+u*w-v*v)
    g = const(t/2)*(u*u*u-w*w*w)+const(a)*u*u*u-const(a0)*w*w*w
    g += const(b)*v*v*w-const(b0)*v*v*u
    z = const(t*G(0, 1))*v*(u*u*u+w*w*w)+const(b+b0)*v*v*v*v
    S = [p*r for p in (D*v, f) for r in R1]+[g+D*B]
    W = [p*r for p in (D*v, f) for r in R2]+[(g+D*B)*r for r in R1]+[z]
    return S, W


def positive(A, d):
    assert A == adj(A, d)
    margins = []
    for i in range(d):
        center = gauss(A[i*d+i])
        assert not center.im
        radius = sum(gauss(A[i*d+j]).size() for j in range(d) if j != i)
        margins.append(center.re-radius)
    return min(margins)


def residue(A, m, r):
    return [[gauss(a).red(m, r) for a in row] for row in A]


def base_estimate(N):
    p0 = [p*r for p in (D*v, v*v) for r in R2]
    last = const(F(1, 2))*(u-w*w*w)+D*(u*w+u*w-v*v)
    p0 += [last*r for r in R1]+[const(G(0, 1))*v*(u+w*w*w)]
    A0 = [coords(p, 4) for p in p0]
    A1 = [coords(p, 4) for p in system(N)[1]]
    assert all(dot(row, eye(5)) == 0 for row in A0)
    cols = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18]
    sub = [[r[i] for i in cols] for r in A0]
    inv = echelon([r+eye(16)[16*i:16*i+16] for i, r in enumerate(sub)])
    assert sorted(inv) == list(range(16))
    weights = [sum(g.size() for g in inv[i][16:]) for i in range(16)]
    assert weights == [3, 2, 9, F(9, 2), 9, 2, 4, 1, 8, 1, 1, 4, 9, F(9, 2), 1, 3]
    for i, j in product(range(16), repeat=2):
        assert dot(inv[i][16:], [r[j] for r in sub]) == int(i == j)
    diff = max(sum(gauss(a-b).size() for a, b in zip(r, s)) for r, s in zip(A0, A1))
    assert diff == F(4456, 93888889) < F(1, 20000)
    assert max(weights)*diff/(1-max(weights)*diff) < F(1, 2000)
    print("Base minor inverse row sums and perturbation bounds passed.")


def quantum(N):
    assert (2**2+1) % 5 == (99**2+1) % 169 == 0
    S, W = system(N)
    A, B = [coords(p, 3) for p in S], [coords(p, 4) for p in W]
    # Permute indices on the *polynomial* array before converting to L_3.
    order = [0, 2, 1, 3]
    for k, index in enumerate([6, 0, 3, 1, 4, 2, 5]):
        for i, j in product(range(4), repeat=2):
            if order[i]+order[j] >= k:
                coeff = gauss(S[index].get((i, j), 0)).red(5, 2)
                assert bool(coeff) == (order[i]+order[j] == k)
    assert modrank(residue(A, 5, 2), 5) == 7
    # R2 is ordered u^2,uv,uw,v^2,vw,w^2. Replace (g+DB)u.
    C = residue(B, 169, 99)
    special = [(x-y) % 169 for x, y in zip(C[10], C[12])]
    assert all(x % 13 == 0 for x in special)
    C[12] = [x//13 for x in special]
    assert C[12] == [a % 13 for a in coords(v*w*w*w, 4)]
    assert modrank(C, 13) == 16
    assert all(dot(row, col) % 13 == 0 for row in C for col in toeplitz(5))
    assert len(echelon(A+[adj(x, 4) for x in A])) == 7
    basis = echelon(B)
    assert len(basis) == 16
    assert len(echelon(B+[adj(x, 5) for x in B]+[coords(p*r, 4) for p in S for r in R1])) == 16
    # Solve W·K = 0, leaving the free entries of the identity in place.
    K = list(map(G, eye(5)))
    for i in basis:
        K[i] = G(0)
    for i, row in basis.items():
        K[i] = -dot(row, K)
    K = [(a+b)/2 for a, b in zip(K, adj(K, 5))]
    assert all(dot(row, K) == 0 for row in B)
    margins = positive(A[-1], 4), positive(K, 5)
    print("4 by 5, N =", N, "residues at 5 and 13 passed. Lower margins in thousandths:",
          [int(1000*x//1) for x in margins])
    return margins


if __name__ == "__main__":
    classical()
    base_estimate(845000001)
    margins = quantum(845000001)
    assert margins[0] >= F(49, 100) and margins[1] >= F(99, 100)
