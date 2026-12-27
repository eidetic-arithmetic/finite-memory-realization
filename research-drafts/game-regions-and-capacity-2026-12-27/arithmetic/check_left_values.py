"""Exact finite checks for left-values.tex on rational diagonal models."""
from fractions import Fraction as Q
from itertools import product


def addresses():
    count = 0
    for t0 in (4, 6):
        for n in range(6):
            t = t0 << n
            s = Q(1, t)
            x = [j*s for j in range(t)]
            nxt = [j*s/2 for j in range(2*t)]
            for j in range(t):
                assert x[j] - x[j-1] == s - (j == 0)
                assert 0 <= x[j] <= 1-s
                assert (x[j] < (n+1)*s-s/2) == (j <= n)
                assert (x[j] < Q(1, 2)-s/2) == (j < t//2)
                assert nxt[j] == x[j]/2
                if j != t-1:
                    assert nxt[j+1] == x[j+1]/2
                assert all(abs(x[j]-z-s/2) >= s/2 for z in x)
                count += 1
    return count


def clip(x):
    return max(0, min(1, x))


def available():
    checks = 0
    a = 8
    for digits in product(range(a), repeat=3):
        for y in [Q(i, 32) for i in range(1, 32)] + [Q(5, 7), Q(17, 23)]:
            x = 0
            weighted = 0
            for n, digit in enumerate(digits):
                w = clip(a**n*(y-x))
                x += Q(digit, a**(n+1))
                w_next = clip(a**(n+1)*(y-x))
                z = a*w - digit - w_next
                if x <= y:
                    assert 0 <= z <= a and z*z <= a*z
                else:
                    assert abs(z) <= a
                weighted += Q(z, a**(n+1))
                assert weighted == y-x-Q(w_next, a**(n+1))
                checks += 1
    return checks


def signed_price(digits):
    """All anchor charges with unequal weights and a possibly nonzero last digit."""
    b, m, ell = 3, 4, 4
    a = 2**b
    lam = Q(m, a)
    levels = len(digits)
    sizes = [a**levels*m**(levels-1-n) for n in range(levels)]
    root = sizes[0]
    dim = ell*root
    offset = [sum(sizes[:n]) for n in range(levels)]
    weights = [1+(11*i + i*i + 19) % 127 for i in range(dim)]
    mass = sum(weights)

    def wt(n, entries):
        return sum(weights[offset[n]+j] for j in entries)

    val = [Q(0)]*(levels+1)
    f = [set() for n in range(levels)]
    for n in reversed(range(levels)):
        val[n] = (digits[n]+val[n+1])/a
        rank = sizes[n]*val[n]
        assert rank.denominator == 1
        f[n] = set(range(int(rank)))

    price = ell*wt(0, f[0])
    for j in range(ell):
        price += val[0]*(sum(weights[j*root:(j+1)*root])-wt(0, range(root)))
    for n, digit in enumerate(digits):
        t = sizes[n]
        whole = set(range(t))
        target = [(a >> i, whole if digit & (a >> i) else set())
                  for i in range(1, b+1)]
        link, differential = set(), 0
        if n+1 < levels:
            child = sizes[n+1]
            assert t == m*child
            for h in range(m):
                source = {j+h*child for j in f[n+1]}
                link.update(source)
                differential += wt(n, source) - wt(n+1, f[n+1])
                differential -= val[n+1]*(
                    wt(n, range(h*child, (h+1)*child))
                    - wt(n+1, range(child)))
        target.append((1, link))
        charge = pos = 0
        for c, indices in target:
            source = sorted(indices)
            parts = a//c
            assert len(source) % parts == 0
            q = len(source)//parts
            image = range(pos, pos+q)
            pos += q
            for k in range(parts):
                charge += c*(wt(n, image)-wt(n, source[k*q:(k+1)*q]))
        assert f[n] == set(range(pos))
        assert a*wt(n, f[n]) == (
            digit*wt(n, whole) + wt(n, link) + charge)
        price -= Q(ell, a)*lam**n*charge
        price -= Q(ell, a*lam)*lam**(n+1)*differential
    assert price == mass*val[0]


if __name__ == "__main__":
    sequences = [(7, 7, 7), (4, 2, 5), (0, 0, 3), (5, 0, 1), (1, 3, 0)]
    for words in sequences:
        signed_price(words)
    print(f"{addresses()} addresses, {available()} prefix checks, "
          f"{len(sequences)} unequal-weight payment models passed.")
