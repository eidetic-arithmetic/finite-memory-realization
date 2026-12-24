"""Test the prediction horizons against correlated binary laws over the rationals."""
from fractions import Fraction as F
from math import comb, prod

from ports_check import moments


def check_law(g):
    """Probability of each specific port string, then direct marginalization."""
    p = len(g)-1
    b = [sum((-1)**j*comb(p-k, j)*g[k+j] for j in range(p-k+1))
         for k in range(p+1)]
    assert min(b) > 0 and g[0] == 1
    for k in range(p+1):
        assert sum(comb(p-k, j)*b[k+j] for j in range(p-k+1)) == g[k]


def earliest(p, a, b, expected):
    """All connected types including padded and unmarked trees."""
    for record in (a, b):
        for row in record:
            check_law(row)
    masks = 0
    found = False
    for cost, labels in moments(p, 1, expected):
        sizes = tuple(map(len, labels))
        def value(record):
            return sum(prod(row[k] for k in sizes) for row in record)
        if value(a) != value(b):
            assert cost == expected, (p, sizes, cost, expected)
            found = True
        masks += 1
    assert found
    return masks


def correlated():
    cases = [
        ((0, 0), (-1, 1)),
        ((-2, 1, 1), (2, -1, -1)),
        ((1, -1, 8, -8), (4, -4, 7, -7)),
        ((-10, -4, -2, 7, 9), (10, 4, 2, -7, -9)),
        ((3, -3, 5, -5, 8, -8), (0, 0, 7, -7, 7, -7)),
    ]
    for p in range(3, 6):
        def law(x):
            return [F(1, 2**k)+(k == p-1)*F(x, 1000*2**p) for k in range(p+1)]
        for x, y in cases:
            m = len(x)
            assert all((sum(i**k for i in x) == sum(i**k for i in y)) == (k < m)
                       for k in range(1, m+1))
            cost = m*p+(m-2+p-3)//(p-2)
            n = earliest(p, list(map(law, x)), list(map(law, y)), cost)
            print("correlated", p, m, cost, n)


def reflect(x):
    p = len(x)
    a = [[t**k for k in range(p+1)] for t in x]
    b = [row.copy() for row in a]
    v = [(-1)**i*comb(p-1, i) for i in range(p)]
    factor = 2*sum(r[p-1]*t for r, t in zip(a, v))/sum(t*t for t in v)
    for row, t in zip(b, v):
        row[p-1] -= t*factor
    return a, b


def deterministic():
    _, bad = reflect([F(1+30*i, 100) for i in range(4)])
    assert bad[0][3] == F(16201, 1000000) > bad[0][2]
    for p in range(3, 8):
        x = [F(1, 2)+F(i, 512) for i in range(p)]
        a, b = reflect(x)
        print("reflection", p, p, 2*p+1, earliest(p, a, b, 2*p+1))
        a = [a[0]]*2
        b = [row.copy() for row in a]
        b[0][p-1] += F(1, 1000*2**p)
        b[1][p-1] -= F(1, 1000*2**p)
        print("perturbation", p, 2, 2*p, earliest(p, a, b, 2*p))


if __name__ == "__main__":
    print("model p m first-discrepancy patterns")
    deterministic()
    correlated()
