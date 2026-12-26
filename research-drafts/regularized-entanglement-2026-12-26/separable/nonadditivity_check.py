"""Exact finite checks for the ten-party construction. Run with python3 -B."""
from collections import Counter
from itertools import product
from functools import lru_cache

p = 7
F = range(p)
M = tuple(tuple(4 + int(i == j) for j in range(3)) for i in range(3))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y)) % p


@lru_cache(None)
def mix(x):
    return tuple(dot(r, x) for r in M)


def change(x, i, a):
    return x[:i] + ((x[i]+a) % p,) + x[i+1:]


@lru_cache(None)
def amplitudes(a):
    """U|a>, seven coefficients e_7(phase)/sqrt(7)."""
    x, y, z = mix(a[:3])
    r, s = a[3:]
    return tuple(((x, y)+mix((r, s, t)), (x*y+z**3+t*z-r*s) % p) for t in F)


def output(o, j, phase):
    """O on the output side, including the quadratic compensation."""
    if not phase:
        return change(o, j, 1), 0
    lam = -3*M[2][j-2] if j >= 2 else 0
    return o, (o[j] + lam*(o[0]**2 + o[1]**2)) % p


def induced_shift(j, phase):
    q = [0]*3
    r = [0]*2
    if not phase:
        if j < 2:
            q[j] = 1
        else:
            r = [M[i][j-2] for i in range(2)]
    elif j >= 2:
        q[2] = M[2][j-2]
    return mix(tuple(q))+tuple(r)


def local_check():
    """Check OU = UP and factor P into local shifts and local phases."""
    assert all(mix(mix(x)) == x for x in product(F, repeat=3))
    assert all((M[0][i]*M[1][j] - M[0][j]*M[1][i]) % p
               for i, j in product(range(3), repeat=2) if i != j)
    zero = (0,)*5
    count = 0
    for j, phase in product(range(5), range(2)):
        shift = induced_shift(j, phase)
        exponents = {}
        for a in product(F, repeat=5):
            ap = tuple((u+v) % p for u, v in zip(a, shift))
            rhs = dict(amplitudes(ap))
            assert len(rhs) == p
            differences = set()
            for out, c in amplitudes(a):
                op, h = output(out, j, phase)
                differences.add((h+c-rhs.pop(op)) % p)
                count += 1
            assert not rhs and len(differences) == 1
            exponents[a] = differences.pop()
        const = exponents[zero]
        local = [[exponents[change(zero, i, t)]-const for t in F] for i in range(5)]
        for a, h in exponents.items():
            assert (const+sum(local[i][a[i]] for i in range(5))-h) % p == 0
    print("Entries checked in ten local symmetry identities:", count)


def lin(x, y, a, b):
    return tuple((a*u+b*v) % p for u, v in zip(x, y))


def rref_planes():
    for i in range(4):
        for j in range(i+1, 4):
            for vals in product(F, repeat=(3-i-1)+(3-j)):
                row = [0]*4
                other = [0]*4
                row[i], other[j] = 1, 1
                it = iter(vals)
                for k in range(i+1, 4):
                    if k != j:
                        row[k] = next(it)
                for k in range(j+1, 4):
                    other[k] = next(it)
                yield tuple(row), tuple(other)


def symplectic_check():
    lines = [(1, t) for t in F] + [(0, 1)]
    labels = list(product(F, repeat=2))
    sets = [{lin(x, x, c, 0) for c in F} for x in lines]
    hist = Counter()
    for a, b, c in product(range(8), repeat=3):
        # Count output labels with product expectation of absolute value one.
        s = sum(lin(u, v, 1, 1) in sets[c] for u in sets[a] for v in sets[b])
        # Independently count input labels whose output on wire three vanishes.
        t = sum(lin(u, v, M[2][0], M[2][1]) in sets[c]
                for u in sets[a] for v in sets[b])
        assert s == t and (s == 49) == (a == b == c)
        hist[s] += 1
    # Compare the rank of the spectator interaction with the number of
    # Weyl labels supported on spectator one after the controlled phase.
    ranks = Counter()
    for x, y in rref_planes():
        if dot(x[:2], y[2:]) != dot(x[2:], y[:2]):
            continue
        L = {lin(x, y, a, b) for a, b in labels}
        pos = {u[:2] for u in L}
        rad = {a for a in pos if all(not dot(a, b) for b in pos)}
        assert {b for a, b in ((u[:2], u[2:]) for u in L) if a == (0, 0)} == {
            b for b in labels if all(not dot(a, b) for a in pos)}
        prod = sum((0, 0)+u[:2] in L for u in L)
        assert prod*len(pos) == 49*len(rad)
        ranks[49//prod] += 1
    assert sum(ranks.values()) == (p+1)*(p**2+1)
    print("Three input lines by purity numerator:", sorted(hist.items()))
    print("Lagrangians by spectator Schmidt rank:", sorted(ranks.items()))


def cubic_check():
    counts = Counter()
    for x, y in rref_planes():
        if dot(x, x) or dot(x, y) or dot(y, y):
            continue
        L = {lin(x, y, a, b) for a, b in product(F, repeat=2)}
        good = 0
        for a, b in product(L, repeat=2):
            ab = tuple(u*v % p for u, v in zip(a, b))
            good += ab in L
        counts[good] += 1
        assert good**18 * 343**4 <= (49**2)**18 * 307**4
    assert sum(counts.values()) == 16
    # Full third derivative of a cubic plus all possible quadratic terms.
    for x, a, b, c, q in product(F, repeat=5):
        def f(t):
            return t**3+q*t**2+3*t+5
        v = f(x+a+b+c)-f(x+a+b)-f(x+a+c)-f(x+b+c)+f(x+a)+f(x+b)+f(x+c)-f(x)
        assert (v-6*a*b*c) % p == 0
    print("Self-dual planes by successful pair count out of 2401:", sorted(counts.items()))


if __name__ == "__main__":
    symplectic_check()
    cubic_check()
    local_check()
