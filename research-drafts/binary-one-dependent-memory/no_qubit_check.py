"""Checks for the three-coordinate process with no finite quantum memory.

The word checks, root isolation and sign test are rational. The final
diagnostic uses high precision and is not part of the proof.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product
from math import log2, ceil

E = (1, 0, 0)


def turn(x):
    return x[2], x[0], x[1]


def flip(x):
    return x[0]+12*x[1]+14*x[2], -x[1], -x[2]


def b(x):
    return flip(turn(x))


def back(x):
    return turn(turn(flip(x)))


def price(x):
    return 6*x[0]+7*x[1]+x[2]


def inside(x):
    return any(100*sum(abs(x[j]) for j in range(3) if i != j) <= 11*x[i] and x[i] > 0
               for i in range(3))


def word(x, w):
    for letter in w:
        x = b(x) if letter == "1" else turn(x)
    return x


def check_words():
    for x in (E, turn(E), turn(turn(E)), (7, -3, 4)):
        assert flip(flip(x)) == x
        assert word(x, "000") == x
        assert word(x, "00100") == back(x)
        assert b(back(x)) == back(b(x)) == x
        assert tuple(i+j for i, j in zip(turn(x), b(x))) == (2*price(x), 0, 0)
        assert tuple(u-12*v+14*w for u, v, w in zip(b(b(b(x))), b(b(x)), b(x))) == x
    total = gaps = 0
    low = Q(1)
    masses = []
    for n in range(14):
        probs = {}
        for letters in product("01", repeat=n):
            w = "".join(letters)
            x = word(E, w)
            assert inside(x) and price(x) > 0
            m = price(x)
            probs[w] = m
            if n:
                low = min(low, Q(m, 12*masses[-1][w[:-1]]))
        assert sum(probs.values()) == 6*12**n
        for w, val in probs.items():
            assert probs[w[::-1]] == val
            for k, letter in enumerate(w):
                if letter == "0":
                    other = w[:k]+"1"+w[k+1:]
                    assert val+probs[other] == 2*masses[k][w[:k]]*masses[n-1-k][w[k+1:]]
                    gaps += 1
        total += len(probs)
        masses.append(probs)
    print(total, "words", gaps, "gap sums", "least tested probability", float(low))


def poly(x):
    return ((x-12)*x+14)*x-1


def roots():
    assert poly(1) and poly(-1)
    intervals = [(Q(7, 100), Q(8, 100)), (Q(12, 10), Q(13, 10)), (Q(10), Q(11))]
    for left, right in intervals:
        assert poly(left)*poly(right) < 0
    assert Q(10**3, 12*11**2) > Q(1, 2)
    assert (1+Q(13, 10)**3)/(12*(10-Q(13, 10))*(Q(12, 10)-Q(8, 100))) < Q(1, 25)
    assert 1/(12*Q(13, 10)*11) > Q(1, 200)
    return intervals


def tables():
    cnt = 0
    for n in (1, 3, 9, 27):
        for i in range(n+1):
            x = word(E, "000"*(n-i)+"111"*i)
            y = x
            for j in range(n+1):
                assert y == word(E, ("111" if i >= j else "00100"*3)*abs(i-j))
                y = word(y, "00100"*3)
                cnt += 1
    print(cnt, "padded products")


def approx(r):
    return D(r.numerator)/D(r.denominator)


def gap(a, c, k, m):
    # Weighted arithmetic mean minus geometric mean at r = k/m.
    if not k or k == m:
        return D(0)
    if 2*k > m:
        return gap(c, a, m-k, m)
    u = D(2*k)/m
    value = a**(1-u)*c**u
    return (gap(a, c, 2*k, m)+(a.sqrt()-value.sqrt())**2)/2


def diagnostic(intervals):
    with localcontext() as ctx:
        ctx.prec = 65
        values = []
        for left, right in intervals:
            for _ in range(250):
                z = (left+right)/2
                if poly(left)*poly(z) < 0:
                    right = z
                else:
                    left = z
            values.append(approx(left))
        nu, mu, lam = values
        c, neg_b, a = [(x**3+1)/(12*(3*x*x-24*x+14)) for x in values]
        b0 = -neg_b
        assert a > 0 and b0 > 0 and c > 0
        for i in range(-20, 21):
            val = a*lam**i-b0*mu**i+c*nu**i
            ref = word(E, ("1" if i >= 0 else "00100")*abs(i))
            assert abs(val-D(price(ref))/6) < D("1e-38")
        t = (nu/lam)**3
        theta = (mu/lam).ln()/(nu/lam).ln()
        print("roots", *map(float, values), "exponent", float(theta))
        for n in (3, 9, 27, 81):
            depth = ceil(log2(10*n*float(-t.ln())))
            m = 2**depth
            k = int((theta*m).to_integral_value())
            r = D(k)/m
            s, h = a/(1-r), c/r
            d = s**(1-r)*h**r
            ratio = max(b0/d*t**((theta-r)*j) for j in (-n, n))
            assert ratio < 1
            for j in range(-n, n+1):
                v = t**j
                val = a+c*v-d*(v**r)
                assert abs(val-gap(s, h*v, k, m)) < D("1e-58")*(1+v)
            # Reuse the same three colors beyond the band in both directions.
            worst = D(0)
            for delta in range(-5*n, 5*n+1):
                z = t**delta
                middle = z**theta
                target = a+c*z-b0*middle
                weight = z**r
                for j in (5*n, 6*n-1, 6*n, 7*n-1, 7*n, 8*n-1):
                    row, i0 = divmod(j+delta, n)
                    col, j0 = divmod(j, n)
                    off = ((row-col+1) % 3-1)*n+i0-j0
                    adj = t**((theta-r)*off)
                    assert abs(off) < 2*n and b0*adj < d
                    if abs(delta) <= n:
                        assert off == delta
                    else:
                        worst = max(worst, abs(b0*(middle-weight*adj))/target)
            assert 0 < worst < D(-4*n).exp()
            print("test radius", n, "dyadic", k, m, "used fraction", float(ratio),
                  "largest relative error outside band", f"{worst:.3e}")


if __name__ == "__main__":
    check_words()
    tables()
    diagnostic(roots())
