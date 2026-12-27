"""Small finite checks for Composite-Curve.md. No optimization libraries needed."""
from math import comb, log2

B = 0.25


def entropy(q):
    if q <= 0 or q >= 1:
        return 0.0
    return -q * log2(q) - (1-q) * log2(1-q)


L = entropy(B) / B


def a(x):
    return 2-entropy(0.5-x)


def ap(x):
    return log2((0.5+x)/(0.5-x))


def inverse(f, lo, hi, value):
    if value <= f(lo):
        return lo
    if value >= f(hi):
        return hi
    for _ in range(48):
        mid = (lo+hi)/2
        if f(mid) < value:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def order(x):
    return L*x/(2-a(x))


def slope(x):
    return 2-L*(2-a(x))/(L+order(x)*ap(x))


def H(r):
    x = inverse(slope, 0, B, r)
    return order(x)*(r-a(x))


def separation():
    for k in range(1, 100):
        r = 1+k/100
        y = inverse(lambda x: a(x)+L*x, 0, B, r)
        assert abs(r-a(y)-L*y) < 1e-12
        assert 0 < H(r) < L*B*(r-1) < L*y
        z = inverse(a, y, 0.5, r)
        lam = (z-y)/(0.5-y)
        assert 0 < lam < 1 and abs(a(y+lam*(0.5-y))-r) < 1e-12
        t = order(y)
        assert abs(2*t-t*a(y)-L*y) < 1e-12


def finite(n):
    m = n//2
    vol = [sum(comb(n, i) for i in range(j+1)) for j in range(m+1)]
    p = [2**(-n*H(2-entropy(min((j+1)/n, 0.5)))) for j in range(m+1)]
    assert p[-1] == 1
    w = [p[0]] + [p[j]-p[j-1] for j in range(1, m+1)]
    assert min(w) >= -1e-13
    # Per-word probability, grouped by Hamming weight.
    mass = [sum(w[i]/vol[i] for i in range(j, m+1)) for j in range(m+1)]
    cdf = 0
    for j in range(m+1):
        cdf += mass[j]*comb(n, j)
        assert cdf >= p[j]-1e-12
        assert vol[j] <= 2**(n*entropy(j/n))*(1+1e-12)
    assert abs(cdf-1) < 1e-12
    for t in (0.125, 0.25, 0.5, 0.75, 0.875):
        x = inverse(order, 0, B, t)
        alpha = 1/(1-t)
        norm = sum(comb(n, j)*v**alpha for j, v in enumerate(mass))**(1/alpha)
        assert 2*t+log2(norm)/n >= t*a(x)-1e-11
    for r in (1.001, 1.05, 1.25, 1.5, 1.75, 1.95, 1.999):
        accept = sum(comb(n, j)*min(1, 2**(-n*(r-a(max(0, 0.5-j/n)))))
                     for j in range(n+1))/(n+1)
        assert accept/4**n <= (1+1e-12)*2**(-n*r)


def splits():
    count = 0
    # x_i = i/16, i=0,...,4. Use integer arithmetic for the radii.
    for m in range(1, 21):
        for n in range(1, 21):
            for i in range(5):
                for j in range(5):
                    r, s = m*(8-i), n*(8-j)
                    assert r//16+s//16 <= (r+s)//16
                    avg = (m*i+n*j)/(16*(m+n))
                    assert abs((m+n)*L*avg-(m*L*i+n*L*j)/16) < 1e-12
                    count += 1
    return count


if __name__ == "__main__":
    separation()
    for length in range(1, 65):
        finite(length)
    print("99 strict separations, 64 finite mixtures,", splits(), "block splits")
