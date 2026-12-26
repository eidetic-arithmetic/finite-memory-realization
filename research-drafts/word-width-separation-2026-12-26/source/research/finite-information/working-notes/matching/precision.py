"""Numerical checks of the two simultaneous read weights, not a proof of size."""

from math import acosh, acos, ceil, cos, exp, log, log1p, pi, sqrt


def logcosh(x):
    return x + log1p(exp(-2*x)) - log(2)


def filter_log(B, r, x):
    if x.is_integer() and 1 <= x <= r:
        return -float("inf")
    value = sum(log(abs(1-x/i)) for i in range(1, r+1))
    a = r
    while a <= B//2:
        degree = ceil(3*r*sqrt(B/a))
        y = (B+a-2*x)/(B-a)
        denom = logcosh(degree*acosh((B+a)/(B-a)))
        top = (logcosh(degree*acosh(y)) if y >= 1
               else log(abs(cos(degree*acos(max(-1., y))))))
        value += top-denom
        a *= 2
    return value


def test(B, r):
    norm = filter_log(B, r, .5)
    assert filter_log(B, r, 0.)-norm <= log(2*B)/2
    count = 0
    for grid in (range(128), range(0, B+1, B//4096),
                 [B*(1-cos(pi*j/3000))/2 for j in range(3001)]):
        for x in grid:
            x = float(x)
            correction = .5*exp(2*(filter_log(B, r, x)-norm))
            score = x-.5+correction
            assert 0 <= score <= B
            if x >= 1 and x.is_integer():
                assert correction <= exp(-r)/16
            count += 1
    return count


if __name__ == "__main__":
    print(sum(test(B, r) for B in (2**15, 2**22) for r in (1, 2, 4, 8)), "filter checks")
