"""Integer coefficient checks in a product-state basis, with two or three lists."""
from collections import Counter
from itertools import product
from math import comb


def pad(poly, j, r):
    """Shuffle a uniform count of 0 and 1 into list j, omitting 1/(r+1)."""
    out = Counter()
    for a, c in poly.items():
        for b in range(r + 1):
            v = list(a)
            v[j] += b
            out[tuple(v)] += c
    return out


def times(x, y):
    out = Counter()
    for u, a in x.items():
        for v, b in y.items():
            out[tuple(i + j for i, j in zip(u, v))] += a * b
    return out


def check(k, n, s):
    # An equal mixture of all-0 and all-1, versus independent fair marginals.
    # Labels 0 and 1 may stand for noncommuting density matrices.
    one = {(0,) * k: 1}
    joint = {(0,) * k: 1 << (k-1), (1,) * k: 1 << (k-1)}
    independent = dict.fromkeys(product((0, 1), repeat=k), 1)
    diff = Counter(joint)
    diff.subtract(independent)
    base = one
    for j in range(k):
        base = pad(base, j, s)
    step = times(diff, base)
    # Product of (A_0 + D/2) in each slot clears every term of degree 0 and 1.
    expansion = Counter()
    c = 0
    for subset in product((0, 1), repeat=k):
        d = sum(subset)
        if d < 2:
            continue
        coeff = (1 << (k-1)) - (1 << (k-d))
        c += abs(coeff)
        for a in product(*(range(s + 1) if not b else (0, s + 1) for b in subset)):
            expansion[a] += coeff * (-1)**sum(b and t == 0 for b, t in zip(subset, a))
    assert step == expansion
    u = v = one
    for _ in range(n):
        u = times(u, joint)
        v = times(v, independent)
    out = times(u, base)
    out.subtract(times(v, base))
    assert sum(map(abs, out.values())) <= 4*n*c*(s + 1)**(k-2)*2**(k*(n-1))
    assert sum(u.values()) == sum(v.values()) == 2**(n*k)
    assert all(u[(i,)*k] == comb(n, i)*2**((k-1)*n) for i in range(n+1))


if __name__ == "__main__":
    assert __debug__
    for case in product((2, 3), range(1, 7), (1, 3, 7)):
        check(*case)
    print("All 36 symmetrized count comparisons passed.")
