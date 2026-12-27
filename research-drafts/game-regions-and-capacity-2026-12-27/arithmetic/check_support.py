"""Exact finite checks for support.tex. No numerical tolerance is used."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def price(a, q, digit, old):
    w = max(-2, min(2, old))
    new = a * old - dot(q, digit)
    wp = max(-2, min(2, new))
    slack = a * w - dot(q, digit) - wp
    assert abs(slack) <= 4 * a
    if new >= -2:
        assert 0 <= slack <= 4 * a
    return new, slack


def prefix_checks():
    calls = 0
    for a in (2, 4):
        qlist = [(Q(i, 3), Q(j, 3))
                 for i, j in product(range(-3, 4), repeat=2)
                 if abs(i) + abs(j) <= 3]
        for q, d, old in product(qlist, product(range(a), repeat=2),
                                 [Q(i, 6) for i in range(-21, 22)]):
            price(a, q, d, old)
            calls += 1
        vertices = [(Q(0), Q(1)), (Q(1, 3), Q(2, 3)), (Q(3, 4), Q(0))]
        for q in qlist:
            y = max(dot(q, v) for v in vertices)
            for d0, d1 in product(product(range(a), repeat=2), repeat=2):
                x1 = tuple(Q(a * i + j, a * a) for i, j in zip(d0, d1))
                if min(max(abs(v[i] - x1[i]) for i in (0, 1))
                       for v in vertices) > Q(2, a * a):
                    continue
                residual, _ = price(a, q, d0, y)
                residual, loss = price(a, q, d1, residual)
                assert residual == a * a * (y - dot(q, x1))
                assert residual >= -2 and loss >= 0
                calls += 2
    return calls


def correction_checks():
    rng = Random(171966)
    m = 4
    for a in (32, 64, 512):
        lam = Q(m, a)
        for n in range(1, 40):
            def samples(k):
                return [Q(rng.randrange(-100, 101), 101) for _ in range(k)]
            f, w, d = samples(n + 1), samples(n + 1), samples(n)
            # Linear expression Lambda_n(Z) in a level trace placeholder.
            c = samples(n)
            sigma = [a*w[i] - d[i] - (m + c[i])*w[i+1] for i in range(n)]
            psi = [a*f[i] - d[i] - (m + c[i])*f[i+1] for i in range(n)]
            rhs = w[0] + lam**n * (f[n]-w[n]) + sum(
                lam**i * (-sigma[i] + psi[i] + c[i]*(f[i+1]-w[i+1])) / a
                for i in range(n))
            assert rhs == f[0]
            assert Q(6*m, a) < 1


def boxes():
    total = 0
    for d in (1, 2, 3, 8, 31):
        def data(k):
            a = Q(1, 2**k)
            return a, a/16, (a/16)**2/(16*(d+1))
        for i in range(1, 23):
            a, s, lam = data(i)
            own = -s*s - (d+1)*lam
            assert own >= -a*a/128 > -(a-s)**2
            for j in range(1, 23):
                if i == j:
                    continue
                b, r, eps = data(j)
                A = max(a, b)
                assert abs(a-b)-s >= 7*A/16
                assert eps*(1+2*d*A/r) <= A*A/64
                assert -(7*A/16)**2 + A*A/64 < own
                total += 1
            for x in (-1, Q(-1, 3), 0, Q(3, 5), 1):
                u = a+s*x
                slope, intercept = Q(-7, 8), Q(5, 9)
                M = -a*a + lam*(intercept - slope*a/s)
                N = 2*a + lam*slope/s
                assert (M + N*u - (2*a*u-a*a))/lam == intercept+slope*x
    return total


if __name__ == "__main__":
    correction_checks()
    print("signed prefix steps", prefix_checks())
    print("strict box comparisons", boxes())
    print("correction and affine transformations passed")
