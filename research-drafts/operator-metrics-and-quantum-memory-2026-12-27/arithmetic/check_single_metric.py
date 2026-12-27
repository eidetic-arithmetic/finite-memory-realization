"""Exact finite checks of the constructions in single-metric.tex."""
from fractions import Fraction as F
from itertools import product


def prefix_maps(n):
    words = ["".join(word) for word in product("01", repeat=n)]
    z = lambda w: F(1, 2**w.find("0")) if "0" in w else 0
    dest = set()
    count = 0
    for w in words:
        j = w.find("0")
        if not 0 <= j < n - 1:
            continue
        b = int(w[j+1])
        v = ("1"*(j+1)+"0" if b else "0"+"1"*j+"0")+w[j+2:]
        assert len(v) == n and v not in dest
        dest.add(v)
        assert z(v) == ((z(w)/2) if b else 1)
        flip = w[:j+1]+str(1-b)+w[j+2:]
        assert z(flip) == z(w)
        count += 1
    assert count == 2**n - 2
    return count


def swaps(n):
    # Coefficients for finite binary fractions with zeros thereafter.
    count = 0
    words = ["".join(w) for w in product("01", repeat=n+2)]
    for digits in product((0, 1), repeat=n):
        z = sum(F(a, 2**(j+1)) for j, a in enumerate(digits))
        prev = 0
        diffs = dict.fromkeys(words, 0)
        coeff = []
        for a in digits:
            c = a-z+2*prev
            assert abs(c) <= 1
            coeff.append(c)
            prev = c
        assert prev == z
        for parity, bit in product((0, 1), repeat=2):
            used = set()
            for j in range(parity, n, 2):
                x, y = "1"*j+"0"+str(bit), "1"*(j+1)+"0"
                for w in words:
                    if w.startswith(x):
                        target = y+w[len(x):]
                        assert w not in used and target not in used
                        used.update((w, target))
                        diffs[w] += coeff[j]
                        diffs[target] -= coeff[j]
        for w in words:
            j = w.find("0")
            if 0 <= j < n:
                assert diffs[w] == digits[j]-z
                count += 1
    return count


def clocks(m):
    count = 0
    for j in range(m):
        last = 2**j
        x = F(1, last)
        D = [x*t for t in range(last+1)]
        R = [int(t == last) for t in range(last+1)]
        assert F(sum(R), len(R)) == x/(1+x)
        for t, d in enumerate(D):
            assert D[(t+1) % len(D)] == (d+x)*(1-R[t])
            assert D.index(t*x) == (last+t+1) % len(D)
            count += 1
    return count


def digits(n):
    count = 0
    for bits in product((0, 1), repeat=n):
        y = sum(F(a, 4**(j+1)) for j, a in enumerate(bits))
        prefix = 0
        for j, a in enumerate(bits):
            gap = F(1, 4**(j+1))
            assert a == int(y-prefix > gap/2)
            prefix += gap*a
            assert 0 <= y-prefix <= gap/3
            if j <= n-2 and a:
                assert gap > F(2, 4**n)
            count += 1
    return count


if __name__ == "__main__":
    print(prefix_maps(10), "prefix maps,", swaps(5), "trace differences,",
          clocks(9), "cyclic steps,", digits(8), "digits checked.")
