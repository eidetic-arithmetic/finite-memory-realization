"""Exact checks for Commutative-Twirls.md. All probabilities are rational."""
from fractions import Fraction as F


def convolve(left, right):
    result = [F(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    return result


def tilt(values, z):
    v = [t * z**i for i, t in enumerate(values)]
    return [t / sum(v) for t in v], sum(v)


def check(d, z, weight, p):
    q = F(d-1, 2*d)
    first = [F(1, 4), F(1, 2), F(1, 4)]
    second = [1-q, F(0), q]
    nu = [x + weight*(y-x) for x, y in zip(first, second)]
    a, b = (1+z)**2 / 4, 1-q+q*z*z
    assert b-a == (z-1)*((d-2)*z-(d+2))/(4*d)
    mu, g2 = tilt(nu, z)
    assert g2 == max(a, b)
    assert mu[1]/2 + mu[2] == p
    # One spare independent pair. Compare the total-count tilt to
    # independently tilted pairs at every count, including odd counts.
    source, target = first, tilt(first, z)[0]
    for n in range(1, 7):
        tilted, mass = tilt(source, z)
        assert mass == a*g2**(n-1)
        assert tilted == target and min(target) > 0
        assert sum(k*x for k, x in enumerate(target)) == 2*((n-1)*p+z/(1+z))
        source, target = convolve(source, nu), convolve(target, mu)


def cases(d):
    q = F(d-1, 2*d)
    if d == 2:
        for z in map(F, (1, 2, 5, 11, 120)):
            yield z, 0, z/(1+z)
        return
    kink = F(d+2, d-2)
    lo, hi = F(d+2, 2*d), F((d-1)*(d+2)**2, 2*d**3)
    assert lo == kink/(1+kink) < hi == q*kink**2/(1-q+q*kink**2)
    for t in range(5):
        w = F(t, 4)
        yield kink, w, lo + w*(hi-lo)
        z = 1 + w*(kink-1)
        yield z, 0, z/(1+z)
        z = kink*(1+w)
        yield z, 1, q*z*z/(1-q+q*z*z)


if __name__ == "__main__":
    total = 0
    for d in (2, 3, 4, 5, 6, 7, 8, 13, 32, 73, 1000):
        for args in cases(d):
            check(d, *args)
            total += 1
    print(total, "tilted couplings,", 6*total, "finite comparisons")
