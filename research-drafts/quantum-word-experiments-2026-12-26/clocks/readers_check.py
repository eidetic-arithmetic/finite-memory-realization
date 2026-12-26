"""Finite exact checks of the combinatorics, certificates and register identities.

Run with python3 -B readers_check.py. The analytic arguments and the
all-length quantifiers are in readers.tex, not inferred from these tests.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod


def patterns(n, a=()):
    if n == len(a):
        yield a
    else:
        for i in range(1, max(a, default=0) + 2):
            yield from patterns(n, a + (i,))


def reduced(a):
    return tuple(x for i, x in enumerate(a) if not i or x != a[i-1])


def below(b, a):
    b, a = reduced(b), reduced(a)
    for selected in combinations(a, len(b)):
        renaming = dict(zip(selected, b))
        if tuple(renaming[x] for x in selected) == b:
            return True
    return False


def properly_colored(b, a):
    b = reduced(b)
    edges = [(i, j) for j in range(len(b)) for i in range(j) if b[i] != b[j]]
    for slots in combinations_with_replacement(range(len(a)), len(b)):
        if all(a[slots[i]] != a[slots[j]] for i, j in edges):
            return True
    return False


def check_order():
    basis = sorted({reduced(b) for b in patterns(5)})
    all_assignments = [a for k in range(1, 7) for a in patterns(k)]
    for b, a in product(basis, all_assignments):
        assert below(b, a) == properly_colored(b, a)
    lower = {a: {b for b in basis if below(b, a)} for a in basis}
    assert all(lower[b] <= lower[a] for a in basis for b in lower[a])
    assert below((1, 2, 1), (1, 2, 1, 2))
    assert not below((1, 2, 3), (1, 2, 1, 2))
    print("order vs. colorings:", len(basis) * len(all_assignments), "pairs")


def high(sigma, d):
    if sigma[0] % 2 == sigma[1] % 2 == 0 and sigma[0] < sigma[1]:
        return True
    for i in set(sigma):
        if sigma.count(i) == len(sigma) - 1 and (i-2) % d + 1 in sigma:
            return True
    return False


def check_form():
    num = 0
    for m in range(3, 7):
        r = 2**m
        s = 3*r + 1
        d = 2*s
        lam = Q(2, 2*d-1)
        # sqrt(K) = u. rho > 1/(4d) and sqrt(lambda*d)<2.
        u = 1 + 2**s * factorial(s) * (2*d**(m-2) * 4*d)**s
        assert 2**s * factorial(s) * (2*d**(m-2))**s * (4*d)**s < u
        assert 2*r-(s-r) == -1 and lam*d < 4
        assert d*(1-lam*d) + Q(d*(d-1)*2**(m-1), u) < 0
        assert lam * (d-1 + Q(1, 1+u*u)) <= 1
        for i, j in combinations(range(1, (d if m == 3 else 12)+1), 2):
            for tail in product((i,j), repeat=m-1):
                word = (i,) + tail
                if j in word:
                    opposite = tuple(j if x == i else i for x in word)
                    assert not (high(word, d) and high(opposite, d))
                    num += 1
        for i in range(1, d+1):
            for h in range(m):
                exc = (i,)*h + ((i-2) % d + 1,) + (i,)*(m-h-1)
                assert high(exc, d)
    # A two-edge version would charge complementary predecessors twice.
    assert high((1, 2), 50) and high((2, 1), 50)
    print("complementary pairs:", num, "and determinant certificates m=3..6")


def check_crossing():
    # Triangle. Leg 1 early, leg 2 late, leg 3 crosses. Each incidence
    # index 0 selects its constant, and 1..d select unnormalized sines.
    d = 4
    ids = range(1, d+1)
    p = {key: (sum((i+1)*t for i,t in enumerate(key))**3 + 7) % 23
         for key in product(range(d+1), repeat=3)}
    w = {key: (prod(t+3 for t in key)**2 + 2) % 31
         for key in product(range(d+1), repeat=3)}

    def side(h, bit):
        return (h, 0) if not bit else (0, h)

    def evaluate(p, w, i, j, k):
        return sum((-1)**(a+b+c) * p[side(i,a)+(k*(1-c),)] *
                   w[side(j,b)+(k*c,)] for a,b,c in product(range(2), repeat=3))

    for i, j in product(ids, repeat=2):
        left = sum(k*k * evaluate(p,w,i,j,k) for k in ids)
        right = 0
        for a, b in product(range(2), repeat=2):
            row, col = side(i,a), side(j,b)
            right += (-1)**(a+b) * (
                sum(k*k * p[row+(k,)] for k in ids) * w[col+(0,)] -
                p[row+(0,)] * sum(k*k * w[col+(k,)] for k in ids))
        assert left == right
    x = [[1] + [i*j-2 for j in ids] for i in range(1, 7)]
    for table, start in ((p, 0), (w, 3)):
        for key in table:
            table[key] = prod(x[start+t][j] for t, j in enumerate(key))
    for i,j,k in product(ids, repeat=3):
        assert evaluate(p,w,i,j,k) == ((x[0][i]-x[1][i]) *
            (x[3][j]-x[4][j]) * (x[2][k]-x[5][k]))
    print("crossing contraction on nonproduct inputs and 64 product entries")


def circle(n):
    s, c = Q(0), Q(1)
    for _ in range(n):
        s, c = (3*s+4*c)/5, (3*c-4*s)/5
    return s, c


def check_copies():
    q = Q(1, 2)
    for counts in product(range(5), repeat=3):
        N = sum(counts)
        for i in range(3):
            a, c = circle(i+1)
            weighted, pending, floor = Q(0), Q(1), Q(1)
            first = second = Q(0)
            for j, n in enumerate(counts):
                for slot in range(n):
                    weighted *= q
                    floor *= q
                    if j == i:
                        b, d = circle(slot+2*j)
                        assert 1-(a-b)**2/4 == (c*c+d*d)/2 + (a+b)**2/4
                        # Scalar read of the selected four-component register.
                        weighted += pending*q*(a-b)**2/4
                        floor *= q
                        first += b
                        second += b*b
                    pending *= q
            assert floor == q**(N+counts[i])
            assert 4*weighted == q**N*(counts[i]*a*a - 2*a*first + second)
    print("375 branch charges vs. compressed discrepancy matrices and floors")


if __name__ == "__main__":
    check_order()
    check_form()
    check_crossing()
    check_copies()
