"""Exact checks for the complex product test. Python 3, standard library."""
from collections import Counter
from itertools import product

p = 7
F = range(p)


def add(x, y, k=1):
    return tuple((u + k*v) % p for u, v in zip(x, y))


def scale(c, x):
    return tuple(c*u % p for u in x)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y)) % p


def form(x, y):
    return (dot(x[::2], y[1::2]) - dot(x[1::2], y[::2])) % p


def ident(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def lin(u, basis):
    x = (0,) * len(basis[0])
    for c, b in zip(u, basis):
        x = add(x, b, c)
    return x


def span(rows):
    return {lin(coeff, rows) for coeff in product(F, repeat=len(rows))}


def rank(rows):
    pivots = {}
    for x in rows:
        for j, v in pivots.items():
            x = add(x, v, -x[j])
        if any(x):
            i = next(i for i, a in enumerate(x) if a)
            pivots[i] = scale(pow(x[i], -1, p), x)
    return len(pivots)


def ell(u):
    a, b, c, d = u
    return tuple(x % p for x in (a, b, c, d, a+c, b+d, a+2*c, b+3*d, a+d, b+c))


def symplectic_basis(generators):
    todo = list(generators)
    result = []
    while any(map(any, todo)):
        x = next(v for v in todo if any(v))
        y = next(v for v in todo if form(x, v))
        y = scale(pow(form(x, y), -1, p), y)
        result.extend([x, y])
        todo = [add(add(v, x, form(y, v)), y, -form(x, v)) for v in todo]
    return result


def completion():
    first = [ell(x) for x in ident(4)]
    matrix = [[form(a, b) for b in first] for a in first]
    assert matrix == [[0, 4, 1, 4], [3, 0, 4, 6], [6, 3, 0, 0], [3, 1, 0, 0]]
    assert (matrix[0][1]*matrix[2][3] - matrix[0][2]*matrix[1][3]
            + matrix[0][3]*matrix[1][2])**2 % p == 2
    S = symplectic_basis(first+ident(10))
    assert len(S) == rank(S) == 10
    assert span(S[:4]) == span(first)
    for i, j in product(range(10), repeat=2):
        assert form(S[i], S[j]) == form(ident(10)[i], ident(10)[j])
    print("Symplectic completion on the ten coordinate generators")
    for row in S:
        print("".join(map(str, row)))
    return S


def weyl(u, x):
    a, b = u
    return (x+a) % p, b*(x+4*a) % p


def phase_check():
    for a, b, c, d, x in product(F, repeat=5):
        u, v = (a, b), (c, d)
        y, f = weyl(v, x)
        z, g = weyl(u, y)
        w, h = weyl(add(u, v), x)
        assert z == w and (f+g-h+4*form(u, v)) % p == 0
    print("Weyl products on basis states:", p**5)


def purity_check(S):
    # All one-copy products of Pauli eigenstates, including all slopes.
    # Count the five images in the chosen lines. Independently transform
    # the ten-dimensional stabilizer and take the kernel on the last 3 outputs.
    lines = [(1, t) for t in F] + [(0, 1)]
    choices = {v: tuple(i for i, w in enumerate(lines) if not form(v, w))
               for v in product(F, repeat=2)}
    terms = Counter()
    alt = set()
    for x in product(F, repeat=4):
        z = ell(x)
        alt.add(z[4:8])
        terms.update(product(*(choices[z[j:j+2]] for j in range(0, 10, 2))))
    assert len(alt) == p**4
    hist = Counter()
    transformed = {}
    for j, i in product(range(5), range(8)):
        z = (0,)*(2*j) + lines[i] + (0,)*(8-2*j)
        coeff = tuple(c for k in range(0, 10, 2)
                      for c in (form(z, S[k+1]), form(S[k], z)))
        assert lin(coeff, S) == z
        transformed[j, i] = coeff[4:]
    for idx in product(range(8), repeat=5):
        k = 5 - rank([transformed[j, i] for j, i in enumerate(idx)])
        assert terms[idx] == p**k
        assert 0 <= k <= 2
        hist[k] += 1
    print("One-copy spectra by log numerator of purity times 49:", sorted(hist.items()))


def code_check(S):
    V = list(product(F, repeat=4))
    # Enumerate self-dual planes in systematic coordinates, allowing any permutation.
    planes = set()
    for a, b, c, d in V:
        if ((a*a+b*b+1) % p or (c*c+d*d+1) % p or (a*c+b*d) % p):
            continue
        for j in range(1, 4):
            v, w = [1, 0, a, b], [0, 1, c, d]
            for x in (v, w):
                x[1], x[j] = x[j], x[1]
            planes.add(frozenset(span([v, w])))
    assert len(planes) == 2*(p+1)
    for L in planes:
        assert len(L) == 49 and all(not dot(u, v) for u in L for v in L)
        # S preserves this joint stabilizer by testing individual generators.
        for z in S:
            for x in L:
                assert all(scale(a, x) in L for a in z)
    for P, Q in product(planes, repeat=2):
        k = len(P & Q)
        # The number of nonzero overlap coefficients is the product of
        # the number of admissible support cosets and character cosets.
        H = {add(a, b) for a in P for b in Q}
        assert k*len(H) == 49**2
        assert (len(H)//49)**2 * k**2 == 49**2
    print("Self-dual planes, ordered basis comparisons:", len(planes), len(planes)**2)


def norm7(coeff):
    # Coefficients of |sum c_j zeta^j|^2 modulo 1+z+...+z^6.
    c = [sum(coeff[j]*coeff[(j+k) % p] for j in F) for k in F]
    return tuple(x-c[-1] for x in c[:-1])


def twirl_check():
    # Two physical registers. Verify the coset sum exactly on a dense,
    # nonstabilizer vector. All amplitudes are integers times a common scale.
    E = list(product(F, repeat=2))
    amp = {x: (2*x[0]+3*x[1]**2+x[0]*x[1]) % 13 - 6 for x in E}
    mass = sum(a*a for a in amp.values())
    M = [(x, y) for x in E for y in E]
    f = {}
    for x, y in M:
        c = Counter()
        for a in E:
            c[dot(y, add(a, x, 4))] += amp[a]*amp[add(a, x)]
        f[x, y] = norm7(c)
    assert tuple(map(sum, zip(*f.values()))) == (mass**2*len(E), 0, 0, 0, 0, 0)
    # M0 acts on register one. The twirl there gives I/7 times the
    # reduced density on register two. Compare both expressions at all 49 cosets.
    red = {(a, b): sum(amp[t, a]*amp[t, b] for t in F) for a, b in E}
    for x, y in E:
        values = (f[(i, x), (j, y)] for i, j in E)
        lhs = tuple(map(sum, zip(*values)))
        c = Counter()
        for a, b in E:
            c[(y*(a-b)) % p] += p*red[a, b]*red[(a+x) % p, (b+x) % p]
        rhs = tuple(c[i]-c[6] for i in range(6))
        assert lhs == rhs
    print("Unnormalized Pauli squares, coset twirls:", len(f), len(E))


if __name__ == "__main__":
    completion_matrix = completion()
    phase_check()
    purity_check(completion_matrix)
    code_check(completion_matrix)
    twirl_check()
