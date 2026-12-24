"""Exact minimax forecast for a block of twice the order.

The direct algorithm is polynomial in the *value* of the horizon.
See the paper for compression when the horizon is given in binary.
Requires python-flint (tested with 0.9.0). A complex rational is a
pair of rationals. Supply integers, fmpq or strings, e.g. ("1/3", 2).
Indices start at zero, including the weights on the future block.
"""
from math import comb
from flint import fmpq as Q, fmpq_mat as Mat


def parts(x):
    """Return exact rational real and imaginary parts."""
    if isinstance(x, (tuple, list)):
        a, b = x
        return Q(a), Q(b)
    return Q(x), Q(0)


def leverage(d, k, i):
    """Absolute Lagrange coefficient for i in 0..d-1 at d+k."""
    return comb(d+k, i)*comb(d+k-i-1, d-i-1)


def envelope(errors, weights):
    """The minimax radius. All sample errors positive and weights nonnegative."""
    e = list(map(Q, errors))
    w = list(map(Q, weights))
    if not e or len(e) % 2 or min(e) <= 0 or not w or min(w) < 0:
        raise ValueError("use 2m positive errors and a nonempty nonnegative weight list")
    return sum((v*sum(a*leverage(len(e), k, i) for i, a in enumerate(e))
                for k, v in enumerate(w) if v), Q(0))


def system(readings, errors, weights):
    """Realification of the complex symmetric system A, b, D."""
    y = [parts(x) for x in readings]
    e = list(map(Q, errors))
    w = list(map(Q, weights))
    radius = envelope(e, w)
    if len(e) != len(y):
        raise ValueError("specify one error per reading")
    if not radius:
        raise ValueError("the system requires a nonzero target")
    while not w[-1]:
        w.pop()
    m = len(y)//2
    order = [(k, i) for k in range(len(w)) for i in range(m)]
    h = len(order)
    a, b = Mat(2*h, 2*h), Mat(2*h, 1)
    u = [leverage(m, k, i) for k, i in order]
    w.extend([Q(0)]*len(w))
    diag = []
    charge = Q(0)
    for l, (k, i) in enumerate(order):
        for j in range(2):
            b[l+j*h, 0] = w[k]*y[m+i][j]
        error = w[k]*e[m+i]
        charge += u[l]*error
        for v, (r, j) in enumerate(order):
            first, second = w[k+r:k+r+2]
            if not (first or second):
                continue
            x, z = (first*y[i+j][f]-second*y[i+j+1][f] for f in range(2))
            a[l, v] = a[l+h, v+h] = x
            a[l+h, v] = z
            a[l, v+h] = -z
            error += u[v]*(first*e[i+j]+second*e[i+j+1])
        diag.append(error/u[l])
        charge += u[l]*error
    assert charge == radius and min(diag) > 0
    return a, b, diag*2, radius


def forecast(readings, errors, weights=(1,)):
    """Return ((real, imag), sharp error) for sum weights[k] * s[2m+k].

    The prediction need not itself come from an admissible recurrence.
    No coefficient, separation or conditioning input is used.
    """
    w = list(map(Q, weights))
    y, e = list(readings), list(errors)
    if not envelope(e, w):
        if len(e) != len(y):
            raise ValueError("specify one error per reading")
        return (Q(0), Q(0)), Q(0)
    a, b, diag, radius = system(y, e, w)
    size = len(diag)
    h = size//2
    d = Mat(size, size)
    inv = Mat(size, size)
    for i, v in enumerate(diag):
        d[i, i] = v
        inv[i, i] = 1/v
    t = a.transpose()*inv
    x = (d+t*a).solve(t*b)
    # Complex transpose in the forecast, Hermitian transpose in the solve.
    real = sum(b[i, 0]*x[i, 0]-b[i+h, 0]*x[i+h, 0] for i in range(h))
    imag = sum(b[i, 0]*x[i+h, 0]+b[i+h, 0]*x[i, 0] for i in range(h))
    return (real, imag), radius


if __name__ == "__main__":
    for w in ([1], [0, 0, 1], [1, 1, 1]):
        print(w, forecast([1, (0, 1)], ["1/10", "1/10"], w))
