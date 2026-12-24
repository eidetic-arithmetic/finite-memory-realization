"""Exact word tests for a binary one-dependent quantum instrument. Standard library only.

Integer 2 by 2 matrices in row order. All numbers in the conditional tests
are computed before rounding. No floating point dynamics near a repeller.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd


I = (1, 0, 0, 1)
J = (0, -1, 1, 0)


def mul(a, b):
    x, y, z, w = a
    p, q, r, s = b
    return x*p+y*r, x*q+y*s, z*p+w*r, z*q+w*s


def tr(a):
    return a[0]+a[3]


def det(a):
    return a[0]*a[3]-a[1]*a[2]


def inv(a):
    x, y, z, w = a
    return w, -y, -z, x


def transpose(a):
    x, y, z, w = a
    return x, z, y, w


def act(a, x):
    return mul(mul(a, x), transpose(a))


def normalize(a):
    g = gcd(*a)
    if next(x for x in a if x) < 0:
        g = -g
    return tuple(x//g for x in a)


def repeat(a, k):
    r = I
    while k:
        if k % 2:
            r = mul(r, a)
        a = mul(a, a)
        k //= 2
    return r


def make(t):
    p, q = t.numerator, t.denominator
    a = normalize((-p*q, -p*p, 3*q*q, -p*q))
    b = mul(a, J)
    e, f = act(transpose(a), I), act(a, I)
    c = tr(f)
    assert 1 < t < 3 and 3 < Q(tr(b)**2, det(b)) < 4
    assert Q(tr(a)**2, det(a)) == 1
    assert det(a) > 0 and det(a) == det(b)
    assert tuple(u+v for u, v in zip(e, act(transpose(b), I))) == (c, 0, 0, c)
    for x in (I, (1, 0, 0, 0), (0, 1, 1, 0)):
        assert tuple(u+v for u, v in zip(act(a, x), act(b, x))) == tuple(tr(x)*y for y in f)
    # The imaginary skew direction would not be erased by this identity.
    assert act(a, J) == act(b, J) != (0, 0, 0, 0)
    for w, m in WORDS.items():
        assert normalize(word(w, (a, b))) == normalize(
            dict(one=I, turn=J, e=e, f=f, ebar=inv(e), bbar=inv(b))[m])
    return (a, b), e, f, c


def word(w, letters):
    r = I
    for i in w:
        r = mul(letters[int(i)], r)
    return r


WORDS = {"000": "one", "100": "turn", "101": "f", "010100": "e",
         "110": "ebar", "00100": "bbar"}


def words(n):
    for xs in product("01", repeat=n):
        yield "".join(xs)


def probabilities(t):
    letters, e, f, c = make(t)
    bound2 = Q(1, 4)-Q(det(e), c*c)
    counts = []
    for n in range(11):
        count = {}
        for s in words(n):
            x = act(word(s, letters), f)
            p = Q(tr(x), c**(n+1))
            assert p > 0
            if n:
                assert counts[-1][s[:-1]] > p
            assert (Q(tr(mul(e, x)), c*tr(x))-Q(1, 2))**2 < bound2
            count[s] = p
        assert sum(count.values()) == 1
        for w, p in count.items():
            assert count[w[::-1]] == p
            for j in range(n):
                changed = w[:j]+str(1-int(w[j]))+w[j+1:]
                assert p+count[changed] == counts[j][w[:j]]*counts[n-j-1][w[j+1:]]
        counts.append(count)
    assert counts[2]["00"] != counts[1]["0"]**2
    print(t, "words", sum(len(d) for d in counts), "bias", float(bound2)**.5)


def panels(n):
    letters, e, f, c = make(Q(2))
    # The 15-bit blocks act from the rightmost digit to the leftmost.
    blocks = ("110"*3+"0"*6, "110"*3+"1"*6)
    backs = ("0"*30+"010100"*3, "00100"*6+"010100"*3)
    for w, u in zip(blocks, backs):
        assert len(w) == 15 and len(u) == 48
        assert normalize(word(w+u, letters)) == I
    mats = [normalize(word("".join(blocks[int(i)] for i in s[::-1]), letters))
            for s in words(n)]
    # A common preparation, an encoding, the inverse selected by the test,
    # then repeated expansion towards the high-probability eigendirection.
    m = 6*n+4
    k = m+6
    prep = repeat(inv(e), k)
    expand = repeat(e, m)
    rows = [act(mul(v, prep), f) for v in mats]
    cols = [mul(expand, inv(v)) for v in mats]
    max_same = Q(0)
    min_other = Q(1)
    for i, z in enumerate(cols):
        for j, x in enumerate(rows):
            y = act(z, x)
            p = Q(tr(mul(e, y)), c*tr(y))
            if i == j:
                max_same = max(p, max_same)
            else:
                min_other = min(p, min_other)
    print("depth", n, "entries", len(rows)**2, "history", 3*k+15*n+48*n+6*m,
          "same max", float(max_same), "other min", float(min_other))
    assert max_same < Q(38, 100) < Q(62, 100) < min_other


if __name__ == "__main__":
    for t in (Q(2), Q(5, 3), Q(26, 15), Q(97, 56), Q(1351, 780)):
        probabilities(t)
    for n in range(1, 7):
        panels(n)
