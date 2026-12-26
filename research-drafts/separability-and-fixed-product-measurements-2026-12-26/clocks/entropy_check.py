"""Exact checks for entropy.tex using the Python standard library."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod


def add(*ps):
    return [sum(p[i] for p in ps if i < len(p)) for i in range(max(map(len, ps)))]


def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i+j] += x*y
    return r


def ratio(D):
    # sin(n theta)/sin(theta) and cos(n theta)/cos(theta), t=sin(theta)^2.
    n = 2*D+1
    def polynomial(parity):
        return add(*(mul([0]*i+[(-1)**i * comb(n, 2*i+parity)],
                         [(-1)**j * comb(D-i, j) for j in range(D-i+1)])
                     for i in range(D+1)))
    s, c = polynomial(1), polynomial(0)
    p = mul(s, s)
    assert add(mul([0, 1], p), mul([1, -1], mul(c, c))) == [1]+[0]*n
    p = [Q(x, n*n) for x in p]
    assert p[0] == 1 and sum(map(abs, p)) <= 64**D
    # Chebyshev recursion supplies the same polynomial.
    polys = [[1], [1, -2]]
    for _ in range(2, D+1):
        polys.append(add(mul([2, -4], polys[-1]), [-v for v in polys[-2]]))
    assert s == add([1], *(mul([2], t) for t in polys[1:D+1]))
    return p


def matvec(a, x):
    return [sum(u*v for u, v in zip(row, x)) for row in a]


def gram(b, band):
    # Uniform choice of Z or X on a qubit with marginal diag(1,b^2)/(1+b^2).
    # Store real symmetric 2x2 effects as their two diagonal and one off-diagonal entry.
    t = Q(1, 1+b*b)
    e = [[Q(i, 4) for i in row] for row in
         [[2, 0, 0], [0, 2, 0], [1, 1, 1], [1, 1, -1]]]
    p = [t*(a+b*b*c) for a, c, _ in e]
    weights = {'G': [t, t*b*b, 2*t*b], 'diag': [t, t*b*b, 0],
               'off': [0, 0, 1]}[band]
    g = [[sum(a*c*w for a, c, w in zip(x, y, weights))/p[i]
          for y in e] for i, x in enumerate(e)]
    return g, p


def apply(a, f, axis):
    return {z: sum(a[z[axis]][j] * f[z[:axis]+(j,)+z[axis+1:]]
                   for j in range(4)) for z in f}


def dot(x, y, law):
    return sum(law[z]*x[z]*y[z] for z in x)


def polynomial(a, D):
    p = ratio(D)
    def column(i):
        x = [0] * 4
        for c in reversed(p):
            x = matvec(a, x)
            x[i] += c
        return x
    return list(zip(*(column(i) for i in range(4))))


def tensor(m):
    bs = [2, 3, 4, 5][:m]
    G, ps = zip(*(gram(b, 'G') for b in bs))
    law = {z: prod(p[i] for p, i in zip(ps, z))
           for z in product(range(4), repeat=m)}
    # Centered equality score on the first two qubits from Section 5.
    k = {z: (int(z[0] == z[1]) if z[0]//2 == z[1]//2 else Q(1, 2)) - Q(5, 8)
         for z in law}
    g = -sum(law[z]*k[z] for z in law)
    u = k
    for i in range(m):
        u = apply(G[i], u, i)
    assert max(u.values()) <= 0
    assert 0 < dot(k, u, law) <= g
    # Independent centered array for all tensor factors.
    h = {z: Q((sum((j+1)*i for j, i in enumerate(z))**2 % 17)-8, 8) for z in law}
    for i in range(m):
        c = apply([ps[i]]*4, h, i)
        h = {z: h[z]-c[z] for z in law}
    for bands in product(('diag', 'off'), repeat=m):
        # Split by two sharp masks at T=2 to test the tensor algebra.
        x, acc = h, {z: 0 for z in h}
        for i in sorted(range(m), key=lambda i: bands[i] != 'off'):
            D = 2 if bands[i] == 'diag' else 1
            U = gram(bs[i], bands[i])[0]
            y = apply(polynomial(U, D), x, i)
            assert dot(y, apply(U, y, i), law)*(2*D+1)**2 <= dot(x, x, law)
            acc = {z: acc[z]+y[z] for z in x}
            x = {z: x[z]-y[z] for z in x}
        assert all(acc[z]+x[z] == h[z] for z in h)


def grouping(m, n):
    # Count the groups in the polynomial split including equal-band ties.
    groups = {}
    for bands in product(range(n), repeat=m):
        order = sorted(range(m), key=lambda i: (-bands[i], i))
        for j in range(m):
            key = tuple((i, bands[i]) for i in order[:j+1])
            groups[key] = groups.get(key, 0)+1
    for key, count in groups.items():
        assigned = {i for i, _ in key}
        last, band = key[-1]
        assert count == prod(band+int(i > last) for i in range(m) if i not in assigned)
    assert sum(groups.values()) == m*n**m
    return len(groups)


def clifford(n):
    # Binary Pauli supports up to scalar phase.
    labels = [(1 << j, (1 << j)-1+(b << j)) for j in range(n) for b in range(2)]
    for i, (x, z) in enumerate(labels):
        for j, (w, y) in enumerate(labels):
            assert ((x & y).bit_count() + (z & w).bit_count()) % 2 == int(i != j)
    basis = {(0, 0)}
    for x, z in labels:
        basis |= {(x ^ w, z ^ y) for w, y in basis}
    assert len(basis) == 4**n
    r = 2*n
    s = Q(2, r)
    assert (s*s+sum(comb(r, j)*s**(2*j) for j in range(2, r+1)))*r*r <= 32


def graphs(s):
    # Three groups of two vertices. Store only the name of the opposite group.
    pairs = [(0, 1), (1, 2), (0, 2)]
    choices = [[None]+list(product(range(2*a, 2*a+2), range(2*b, 2*b+2)))
               for a, b in pairs]

    def bit(u, v):
        return 1 << (3*u+v//2)

    def bits(edge):
        if edge is None:
            return 0
        u, v = edge
        return bit(u, v) + bit(v, u)

    lam = Q(1, 64)
    amp, graphs_by_code = {}, {}
    for g in product(*choices):
        edges = list(filter(None, g))
        if any(sum(u in e for e in edges) > s for u in range(6)):
            continue
        code = sum(map(bits, edges))
        assert code not in amp
        graphs_by_code[code] = g
        amp[code] = lam**len(edges)
    norm = sum(x*x for x in amp.values())

    def apply_centered(v, edge):
        result = {}
        flip = bits(edge)
        for code, x in v.items():
            result[code ^ flip] = result.get(code ^ flip, 0)+x/8
            if (code & flip).bit_count() == 1:
                result[code] = result.get(code, 0)-x/4
        return result

    count = 0
    for reps in product(range(2), range(2, 4), range(4, 6)):
        edges = [(reps[a], reps[b]) for a, b in pairs]
        for mask in range(1, 8):
            v, flip = amp, 0
            for j, edge in enumerate(edges):
                if mask >> j & 1:
                    v = apply_centered(v, edge)
                    flip ^= bits(edge)
            mean = sum(x*v.get(code, 0) for code, x in amp.items())/norm
            assert abs(mean) <= lam**mask.bit_count()
            if mask.bit_count() == 1:
                assert mean >= lam/8
            for code, g in graphs_by_code.items():
                other = graphs_by_code.get(code ^ flip)
                if other is not None:
                    count += 1
                    for j in range(3):
                        if mask >> j & 1:
                            assert {g[j], other[j]} == {None, edges[j]}
                        else:
                            assert g[j] == other[j]
    return count


if __name__ == '__main__':
    for D in range(1, 51):
        ratio(D)
    print('Exact Chebyshev identities for degrees 2 through 100 (even).')
    for m in (2, 3):
        tensor(m)
    print('Weighted Gram and telescope checks on two and three noncommuting local POVMs.')
    print('Groups checked:', sum(grouping(m, 4) for m in range(2, 7)))
    for n in range(1, 9):
        clifford(n)
    print('Clifford products and entropy estimates through 8 qubits.')
    print('Legal graph transitions:', graphs(1)+graphs(2))
