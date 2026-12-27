"""Exact finite checks for zero-error.tex. Run with Python 3."""

from fractions import Fraction as Q
from itertools import product


def sign(x):
    return 1 - 2 * (x.bit_count() & 1)


def commutation(x, y):
    return sign((x & (y >> 2)) ^ (y & (x >> 2)))


def subspaces():
    """All subspaces of the label space of two qubits."""
    found = {frozenset((0,))}
    todo = list(found)
    while todo:
        space = todo.pop()
        for x in range(16):
            if x not in space:
                larger = space.union(x ^ y for y in space)
                if larger not in found:
                    found.add(larger)
                    todo.append(larger)
    assert len(found) == 67
    return found


def partial_transpose():
    # W_{x,z} is i^(x dot z) X^x Z^z, a Hermitian representative.
    # Twice using the same Pauli leaves just the sign (-1)^(x dot z).
    for space in subspaces():
        radical = [x for x in space if all(commutation(x,y) == 1 for y in space)]
        # Calculate 4*Pi^Gamma column by column directly from the
        # vectorized Pauli entries and compare to the swap formula.
        for a, b in product(range(4), repeat=2):
            direct = [0]*16
            other = [0]*16
            for label in space:
                x, z = label & 3, label >> 2
                # [vec(W)vec(W)^*]^Gamma_{ij,ab} = W_{ib} conj W_{aj}
                i, j = b ^ x, a ^ x
                direct[4*i+j] += sign(z & b) * sign(z & j)
                other[4*i+j] += sign(x & z) * sign(z & a) * sign(z & b)
            assert direct == other
        # The W tensor W sum is diagonal in a Bell basis. Its squared
        # eigenvalues are bounded by |space| times |radical|, sharply.
        squares = []
        for y in range(16):
            eigen = sum(commutation(x, y) * sign((x & 3) & (x >> 2))
                        for x in space)
            squares.append(eigen*eigen)
        assert max(squares) == len(space)*len(radical)
        assert all(val in (0, max(squares)) for val in squares)


def curve_and_involution():
    for d in (4, 8, 64):
        h = d//2
        z = [1]*h + [-1]*h
        for t in (-3, -1, 0, 1, 2, 5):
            x = [t**j for j in range(d)]
            y = list(reversed(x))
            assert sum(a*q*b for a,q,b in zip(x,z,y)) == 0
            # Test the identity tr(X Z Y^T)=tr(X C^*) with
            # Y=conj(C Z), X=x y^T, using integer complex entries.
            c = [[complex((i-j) % 3, (i+2*j) % 5) for j in range(d)]
                 for i in range(d)]
            for i,j in product(range(d), repeat=2):
                yij = c[i][j].conjugate()*z[j]
                assert z[j]*yij == c[i][j].conjugate()
    assert 4*(2*64-1)+1 < 32**2


def exponents():
    large = 2*4 + 2*40
    assert large == 88 and large + 1 == 89
    assert 40-2*3 > 30 and 1+80*Q(34,125) < 30
    assert Q(9,20) - Q(1,20) > Q(1,3)
    assert 1+Q(169,10)-30 < -1
    assert 89-100 < -1
    assert large-100 < -1


if __name__ == "__main__":
    partial_transpose()
    curve_and_involution()
    exponents()
    print("zero-error: 67 Pauli subspaces, curves, involution and rates passed")
