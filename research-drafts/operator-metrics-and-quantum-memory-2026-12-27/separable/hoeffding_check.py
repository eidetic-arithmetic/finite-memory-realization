"""Exact finite checks for Hoeffding.md. No optimizer is needed."""
from fractions import Fraction as F
from math import comb, log2


def flag(m, k):
    # Probability of one specified word with k one-flags under the
    # uniform [0,1/2] mixture, by expanding the (1-t) factors.
    return sum((-1)**j * comb(m-k, j) * F(1, 2**(k+j)*(k+j+1))
               for j in range(m-k+1))


def flags():
    prev = [F(1)]
    all_fixed = [F(1)]
    max_mixed = [F(0)]
    domino = [F(1), F(1, 3)]
    for n in range(1, 33):
        law = [flag(n, k) for k in range(n+1)]
        assert min(law) > 0
        assert sum(comb(n, k)*q for k, q in enumerate(law)) == 1
        assert law[n] == F(1, 2**n*(n+1))
        assert [u+v for u, v in zip(law, law[1:])] == prev
        prev = law
        # A partition with a mixed block has one of the following
        # first blocks. Flag probabilities depend only on the lengths.
        all_fixed.append(F(1, 2**n))
        max_mixed.append(max(max(flag(j, j)*all_fixed[n-j],
                                 all_fixed[j]*max_mixed[n-j])
                             for j in range(1, n+1)))
        assert max_mixed[n] == all_fixed[n]/2
        if n >= 2:
            domino.append(max(domino[n-1]/3, domino[n-2]/4))
        assert domino[n] == all_fixed[n]*(F(2, 3) if n % 2 else 1)
    assert F(3+1, 12) == F(1, 3)


def dot(u, v):
    return sum(x*y for x, y in zip(u, v))


def overlap():
    # Effects t*|z><z|, unequal states in distinct real spectral bases.
    u = [(1, 0), (0, 1)]
    total = 0
    for a, b, d in ((3, 4, 5), (5, 12, 13), (15, 8, 17)):
        v = [(F(a, d), F(b, d)), (-F(b, d), F(a, d))]
        assert [dot(x, y) for x in v for y in v] == [1, 0, 0, 1]
        for z in (u[0], *v, (F(4, 5), F(-3, 5))):
            for t in (F(0), F(1, 4), F(1)):
                p, q = (F(4, 7), F(3, 7)), (F(1, 8), F(7, 8))
                alpha = 1-t*sum(pi*dot(x, z)**2 for x, pi in zip(u, p))
                beta = t*sum(qj*dot(y, z)**2 for y, qj in zip(v, q))
                for mask in range(1, 16):
                    C = [divmod(i, 2) for i in range(4) if mask >> i & 1]
                    mass = sum(p[i]*dot(u[i], v[j])**2 for i, j in C)
                    ratio = max(p[i]/q[j] for i, j in C)
                    assert mass <= 2*(alpha + beta*ratio)
                    total += 1
    return total


if __name__ == "__main__":
    flags()
    print("32 flag lengths and", overlap(), "overlap inequalities passed")
    gap = .75*log2(1.5) + .25*log2(.5)
    print("H, G, relative entropy rate in bits:", 2*gap, gap, 1+.5*log2(4/3))
