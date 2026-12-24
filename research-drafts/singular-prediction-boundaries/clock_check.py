"""Integer Bernstein certificate for clock.tex. Independent of floating point."""
from fractions import Fraction as F
from math import comb

# D=(1+a^4)(1+a+a^2), A*D=(1+a^3)(1+a), B*D=2a^3
D = (1, 1, 1, 0, 1, 1, 1)
AD = (1, 1, 0, 1, 1, 0, 0)
BD = (0, 0, 0, 2, 0, 0, 0)


def prices(D, A, B, b, c):
    # After clearing D, from the lower and upper inequalities respectively.
    return ((b*A, -D, c*(D+B), -b*(D-A), 0, c*B),
            (B, 0, b*(B-A), D+B, -c*D, b*(D+B-A)))


def initial(low, high, b, c, which):
    # Substitute a=(low+high*z)/(1+z), homogenize to degree six.
    table = [[0]*6 for k in range(7)]
    for i in range(7):
        p = prices(D[i], AD[i], BD[i], b, c)[which]
        for j in range(i+1):
            for k in range(6-i+1):
                r = comb(i, j)*comb(6-i, k)*low**(i-j)*high**j
                for m in range(6):
                    table[j+k][m] += r*p[m]
    # Divide homogeneous coefficients by the binomial factors to
    # get the Bernstein net on z/(1+z), x/(1+x) in [0,1]^2.
    return [[F(val, comb(6, i)*comb(5, j))
             for j, val in enumerate(row)] for i, row in enumerate(table)]


def halve(row):
    left, right = [], []
    while row:
        left.append(row[0])
        right.append(row[-1])
        row = [(x+y)/2 for x, y in zip(row, row[1:])]
    return left, right[::-1]


def certify(table, depth=0):
    assert depth < 25, "certificate did not close"
    if min(min(row) for row in table) >= 0:
        return 1
    # Transpose after every split, alternating the two variables.
    return sum(certify(list(zip(*half)), depth+1)
               for half in zip(*(halve(row) for row in table)))


def moderate():
    for lo, hi, b, c in [(1, F(3, 2), 1, 1),
                         (F(3, 2), F(17, 5), F(13, 9), F(33, 14))]:
        for which in (0, 1):
            count = certify(initial(lo, hi, b, c, which))
            print(f"{lo} to {hi}, {['lower', 'upper'][which]} slack, {count} rectangles")


def exp_upper(z):
    assert 0 <= z <= 2
    term = total = F(1)
    for j in range(1, 13):
        term *= z/j
        total += term
    return total+2*term*z/13


def large():
    a, K, l = 7, F(1006, 1000), F(1002, 1000)
    r = a**3
    assert F(r+1, r-1) < K < l**3

    def bound(R):
        return K*(1+l*R)**3*(1+l*R/a)**3*exp_upper(F(R, 5000)+3*l*R/(a*(a-1)))

    tail = bound(16)/16**6/(1-F(1, 16**2))
    assert bound(5)/5**4 < F(26, 10) and tail < F(34, 1000)
    assert 2*K+F(26, 10)+tail < F(47, 10)
    assert 1-F(47, 10)/a**2-3*F(1, a**4) > F(9, 10)

    weights = (10, -15, 6, -1)

    def moment(j, absolute=False):
        return sum((abs(w) if absolute else w)*F(i, 3)**j
                   for i, w in enumerate(weights))

    assert [moment(j) for j in (0, 2, 3, 4, 5)] == [0, 0, F(2, 9), 0, -F(66, 243)]
    delta = F(5, 1000)
    assert (r+1+delta)/(r-1-2*delta) < K
    main = (1-(1+delta)/r)*F(9, 10)*moment(3)
    loss = K/r*sum(c*moment(j, True) for c, j in
                   [(1+delta, 0), (3+2*delta, 3), (2+delta, 6)])
    cross = (1+(1+delta)/r)*(5*abs(moment(5))/a**2+3*moment(7, True)/a**4)
    assert main > F(199, 1000) and loss < F(134, 1000) and cross < F(30, 1000)
    assert main > loss+cross+tail
    print("For a >= 7 the four samples contradict the assumed error and dimension.")


if __name__ == "__main__":
    moderate()
    large()
