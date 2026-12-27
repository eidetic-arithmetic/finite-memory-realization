"""Exact finite checks for perfect-quantum.tex."""

from fractions import Fraction as Q
from itertools import product


def sign(a):
    return 1-2*(a.bit_count() & 1)


def pad(n):
    # On matrix units, X^x Z^z contributes the indicated sign.
    d = 2**n
    for i, j in product(range(d), repeat=2):
        average = [0]*(d*d)
        for x, z in product(range(d), repeat=2):
            u, v = i ^ x, j ^ x
            amplitude = sign(z & (i^j))
            average[d*u+v] += amplitude
            # Decoding Z^z X^x inverts this action for every label.
            a, b = u ^ x, v ^ x
            assert (a,b) == (i,j)
            assert amplitude * sign(z & (a^b)) == 1
        # Unnormalized sum over d^2 Pauli labels.
        for a,b in product(range(d), repeat=2):
            assert average[d*a+b] == (d if i == j and a == b else 0)


def leading():
    # Products of two curve matrices in the 4-dimensional example.
    d = 4
    p = {(i,j): (3*i+j) % 5 - 2 for i,j in product(range(d), repeat=2)}
    q = {(i,j): (i-2*j) % 3 - 1 for i,j in product(range(d), repeat=2)}
    p_exp = {k: v for k,v in p.items() if v}
    first = max(p_exp)
    for a,b in product(range(2), repeat=2):
        q_exp = {
            (d-1-i,d-1-j): v*(-1)**(a*(i>=d//2)+b*(j>=d//2))
            for (i,j),v in q.items() if v
        }
        second = max(q_exp)
        total = tuple(x+y for x,y in zip(first,second))
        coeff = {}
        for (k,l),u in p_exp.items():
            for (h,g),v in q_exp.items():
                key = k+h,l+g
                coeff[key] = coeff.get(key,0) + u*v
        assert max(coeff) == total
        assert coeff[total] == p_exp[first]*q_exp[second]


def parameters():
    groups, eta = Q(21,10), Q(51,50)
    targets = 2*groups + Q(27,2)
    assert targets == Q(177,10)
    assert max(1-groups/2, 2-Q(47,10), 1-eta, targets-18) <= -Q(1,50)
    assert 1+(targets+1)-30 <= -1
    assert 88 - 100 < 0
    for k in range(20, 201, 20):
        b = 2**k
        r = 100*k
        q = (b-r)//2
        assert 2*q == b-r
        assert q-(b+r)//2 == -r


if __name__ == "__main__":
    for n in (1,2,3):
        pad(n)
    leading()
    parameters()
    print("perfect-quantum: Pauli recovery, coefficient signs and exponents passed")
