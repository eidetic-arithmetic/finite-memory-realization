"""Exact finite calculations for the two reductions in Appendix I.

All Clifford entries are Gaussian integers of very small magnitude.
Use pairs of ordinary integers to avoid floating-point arithmetic.
"""

from itertools import combinations, product


def mat(n, f):
    return tuple(tuple(f(i, j) for j in range(n)) for i in range(n))


def lin(*terms):
    return mat(len(terms[0][1]), lambda i, j: sum(a * b[i][j] for a, b in terms))


def flat(a):
    return [x for row in a for x in row]


def rank(rows, p):
    rows = [r[:] for r in rows]
    k = 0
    for j in range(len(rows[0])):
        t = next((i for i in range(k, len(rows)) if rows[i][j] % p), None)
        if t is None:
            continue
        rows[t], rows[k] = rows[k], rows[t]
        s = pow(rows[k][j], -1, p)
        for i in range(k + 1, len(rows)):
            a = rows[i][j] * s
            rows[i] = [(x - a*y) % p for x, y in zip(rows[i], rows[k])]
        k += 1
    return k


def unit(i, j):
    return mat(5, lambda a, b: int((i, j) == (a, b)))


def sym(i, j):
    return lin((1, unit(i, j)), (1, unit(j, i)))


def reductions():
    rs = [lin((1, sym(i, j+1)), (-1, sym(i+1, j)))
          for i, j in combinations(range(4), 2)]
    ds = [lin((55, unit(i, i)), (3, r)) for i, r in enumerate(rs)]
    g = lin(*[(1, d) for d in ds[:5]])
    assert all(g[i][i] > sum(abs(x) for j, x in enumerate(g[i]) if i != j)
               for i in range(5))
    assert all((x-y) % 3 == 0 for i, d in enumerate(ds)
               for x, y in zip(flat(d), flat(unit(i, i))))
    skews = [lin((1, unit(i, j)), (-1, unit(j, i)))
             for i, j in combinations(range(5), 2)]
    rows = [flat(d) for d in ds + skews]
    hankel = [flat(mat(5, lambda i, j: int(i+j == t))) for t in range(9)]
    assert rank(rows, 5) == 16 and rank(hankel, 5) == 9
    assert all(sum(x*y for x, y in zip(a, b)) % 5 == 0
               for a in rows for b in hankel)
    print("G strictly diagonally dominant, five variable diagonal entries mod 3")
    print("mod 5 complementary ranks 16 and 9, 144 zero pairings")


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def total(seq):
    a, b = zip(*seq)
    return sum(a), sum(b)


def compose(x, y):
    return mat(len(x), lambda i, j: total(mul(a, y[i2][j])
                                          for i2, a in enumerate(x[i])))


def kron(x, y):
    n = len(y)
    return mat(len(x)*n, lambda i, j: mul(x[i//n][j//n], y[i%n][j%n]))


def clifford():
    z, a, b, i, j = (0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)
    one, x, y, w = ((a, z), (z, a)), ((z, a), (a, z)), ((z, j), (i, z)), ((a, z), (z, b))
    gs = [kron(x, one), kron(y, one), kron(w, x), kron(w, y), kron(w, w)]
    for g in gs:
        assert mat(4, lambda r, s: (g[s][r][0], -g[s][r][1])) == g
    for r, s in product(range(5), repeat=2):
        p, q = compose(gs[r], gs[s]), compose(gs[s], gs[r])
        assert mat(4, lambda u, v: total((p[u][v], q[u][v]))) == mat(
            4, lambda u, v: (2 * int(r == s and u == v), 0))
    # Select one variable per site. The only surviving matrix is a
    # scalar times a signed permutation over each field extension.
    for g, h in product(gs, repeat=2):
        m = kron(g, h)
        assert compose(m, m) == mat(16, lambda r, s: a if r == s else z)
    print("5 Hermitian generators, 25 Clifford identities and 25 two-site tests")


if __name__ == "__main__":
    reductions()
    clifford()
