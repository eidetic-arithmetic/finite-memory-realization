"""Exact finite-field checks for five.tex. Run with python3 -B."""
from itertools import product

T = [[0, 0, 1], [1, 0, 1], [0, 1, 0]]
# Paired order (position, momentum) on each of the four modes.
PI = [
    [2, 0, 2, 2, 1, 1, 0, 2],
    [0, 2, 1, 2, 2, 1, 0, 0],
    [2, 1, 2, 0, 0, 0, 0, 2],
    [2, 2, 0, 2, 1, 2, 2, 0],
    [1, 2, 2, 0, 1, 0, 0, 1],
    [1, 1, 2, 0, 0, 1, 2, 2],
    [0, 1, 0, 1, 2, 2, 0, 0],
    [0, 0, 1, 0, 1, 0, 0, 0],
]


def transpose(a):
    return [list(r) for r in zip(*a, strict=True)]


def mul(a, *args):
    for b in args:
        assert len(a[0]) == len(b)
        cols = transpose(b)
        a = [[sum(x*y for x, y in zip(r, c, strict=True)) % 3
              for c in cols] for r in a]
    return a


def add(a, b, scale=1):
    return [[(x+scale*y) % 3 for x, y in zip(u, v, strict=True)]
            for u, v in zip(a, b, strict=True)]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def symplectic(n):
    return [[(1-2*(i % 2)) % 3 if i ^ 1 == j else 0
             for j in range(2*n)] for i in range(2*n)]


def rank(a):
    a = [row.copy() for row in a]
    r = 0
    for j in range(len(a[0])):
        k = next((s for s in range(r, len(a)) if a[s][j]), None)
        if k is None:
            continue
        a[k], a[r] = a[r], a[k]
        inv = pow(a[r][j], -1, 3)
        a[r] = [x*inv % 3 for x in a[r]]
        for i in range(r+1, len(a)):
            a[i] = [(x-a[i][j]*y) % 3 for x, y in zip(a[i], a[r], strict=True)]
        r += 1
    return r


def interleave(a, b):
    """Direct sum on all positions and all momenta, respectively."""
    return [[(a if i % 2 == 0 else b)[i//2][j//2] if i % 2 == j % 2
             else 0 for j in range(2*len(a))] for i in range(2*len(a))]


def first_split():
    assert mul(T, T, T) == add(T, identity(3))
    assert all((x**3-x-1) % 3 for x in range(3))
    weight = [[2, 0, 0, 0]] + [[0]+r for r in T]
    other = add(identity(4), weight, -1)
    x = interleave(weight, identity(4))
    y = interleave(other, identity(4))
    assert rank(x) == rank(y) == 8
    lam = interleave(weight, transpose(weight))
    j = symplectic(4)
    assert mul(transpose(x), j, x) == mul(j, lam)
    assert mul(transpose(y), j, y) == mul(j, add(identity(8), lam, -1))
    assert add(add(identity(8), lam), mul(lam, lam, lam), -1) == [
        r if i < 2 else [0]*8 for i, r in enumerate(identity(8))]
    print("Two nonsingular pullbacks, symplectic sum, first mode isolated")


def second_split():
    j = symplectic(4)
    assert mul(PI, PI) == PI and rank(PI) == 4
    assert mul(transpose(PI), j) == mul(j, PI)
    d = [r[2:] for r in PI[:2]]
    star = [r[:2] for r in PI[2:]]
    c = [r[2:] for r in PI[2:]]
    assert mul(d, star) == identity(2)
    assert mul(star, d) == add(c, mul(c, c), -1)
    t = interleave(T, transpose(T))
    loop = mul(d, t, c, t, t, star)
    assert loop == [[0, 2], [2, 1]]
    plane = [v[2:] for v in product(range(3), repeat=8)
             if not any(v[:2]) and mul([list(v)], transpose(PI)) == [list(v)]]
    assert len(plane) == 9 and rank(mul(plane, symplectic(3), transpose(plane))) == 2
    print("Symplectic projection of rank four, plane of order nine, loop", loop)


def phases():
    for x, y, a in product(range(3), repeat=3):
        s, z = (x+y) % 3, (2*x-2*y) % 3
        assert (z+2*s) % 3 == x and (-z-s) % 3 == y
        assert (s*s+z*z-2*x*x-2*y*y) % 3 == 0
        delta = ((s+a) % 3)**3-s**3
        assert (delta-a**3-3*a*s*s-3*a*a*s) % 9 == 0
        assert (delta+3*a*z*z-a**3-6*a*(x*x+y*y)-3*a*a*(x+y)) % 9 == 0
    print("All ternary shifts, ninth-root phases and local compensation")


if __name__ == "__main__":
    first_split()
    second_split()
    phases()
