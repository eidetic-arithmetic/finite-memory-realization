"""Logarithmic clocks. Test the time update and sample both sides of the transition."""
from fractions import Fraction as F
from math import comb, exp, log, log1p, sqrt


def difference(q, n, j):
    return sum((-1)**(j-i)*comb(j, i)*(n+i)**q for i in range(j+1))


def register(q, n, steps):
    delta = [difference(q, n, i) for i in range(q+1)]
    assert min(delta) > 0
    entries = [F(v, u) for u, v in zip(delta, delta[1:])]
    assert all(e <= F(q*2**q, n) for e in entries)
    v = [F(delta[0])] + [F(0)]*q
    for i in range(steps):
        assert sum(v) == (n+i)**q
        v = [v[0]] + [y+e*x for e, x, y in zip(entries, v, v[1:])]


def logistic(x):
    if x < 0:
        return exp(x)/(1+exp(x))
    return 1/(1+exp(-x))


def sample(beta, n, L):
    # h=exp(-2y)(1+y)^beta, y=-log|sin theta|. r=4.
    # f_n=n^L(1+4^n exp(-2y)(n log 2)^beta).
    c = log(2)
    f = (1+1/n)**L
    bound = max(abs(f-1), 4*abs(f*(1+1/n)**beta-1))
    for i in range(-1024, 1025):
        y = max(0, c*n+i/32)
        w = logistic(2*(c*n-y)+beta*log(c*n))
        p = 1+3*logistic(2*(c*n-y)+beta*log1p(y))
        bound = max(bound, abs(f*((1-w)+4*(1+1/n)**beta*w)-p))
    return bound


if __name__ == "__main__":
    for q in range(10):
        for n in (1, 16, 256):
            register(q, n, 60)
    print("All 1,800 register weights agree exactly.")
    print("Sampled normalized errors at n=16, 64, 256, 1024, 4096")
    for beta, L in [(-1, 1), (1, 0), (0.5, 0), (sqrt(2), 0)]:
        where = "fixed" if isinstance(beta, int) else "varying"
        vals = [sample(beta, 4**k, L) for k in range(2, 7)]
        print(f"beta={beta:.4f} {where:8}", *(f"{x:.5f}" for x in vals))
