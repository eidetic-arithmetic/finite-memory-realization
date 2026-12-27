"""Exact rational checks for matching.tex. No eigensolver or coding oracle."""
from fractions import Fraction as Q
from itertools import product


def modes():
    # q_i = a_i^2 / scale, with rational sqrt ratios.
    a = (15, 5, 3, 1)
    scale = sum(x*x for x in a)
    sites = range(4)
    freq = [Q(1), Q(3, 5), Q(5, 13)]
    # Low bit first. Entries of the signed permutation row by row.
    labels = [0, 1, 2]
    signs = [[1, -1, -1, 1], [1]*4, [1, -1, 1, -1]]
    laws = [(Q(1, 3), Q(2, 3), Q(1, 3)),
            (Q(0), Q(3, 5), Q(4, 5)),
            (Q(1), Q(0), Q(0)), (Q(0), Q(0), Q(0))]

    def entry(coefs, i, j):
        k = i ^ j
        return signs[k][i]*coefs[k] if k in labels else Q(0)

    for c in laws:
        assert sum(x*x for x in c) <= 1
        weights = {s: Q(0) for s in freq}
        for i, j in product(sites, repeat=2):
            val = entry(c, i, j)
            assert val == entry(c, j, i)
            total = sum(entry(c, i, k)*entry(c, k, j) for k in sites)
            assert total == (i == j)*sum(x*x for x in c)
            if val:
                s = Q(2*a[i]*a[j], a[i]**2 + a[j]**2)
                weights[s] += Q(a[i]**2 + a[j]**2, 2*scale)*val**2
        assert [weights[s] for s in freq] == [x*x for x in c]
        for d in laws:
            corr = sum(Q(a[i]*a[j], scale)*entry(c, i, j)*entry(d, j, i)
                       for i, j in product(sites, repeat=2))
            assert corr == sum(x*y*s for x, y, s in zip(c, d, freq))
    print("two common modes:", len(laws)**2, "law pairs")


def random_bins():
    # Four positive, noncommuting blocks specified by their real entries.
    blocks = [(3, 1, 1, 2), (1, -1, -1, 4), (1, 0, 0, 0), (2, 2, 2, 2)]
    scale = sum(a+d for a, b, c, d in blocks)
    for m in range(1, 6):
        total = 0
        for f in product(range(m), repeat=len(blocks)):
            for j, k in product(range(m), range(4)):
                val = sum((m*(f[i] == j)-1)*w[k] for i, w in enumerate(blocks))
                total += val**2
        assert Q(total, m**(len(blocks)+2)*scale**2) == (
            Q(m-1, m*scale**2)*sum(x*x for block in blocks for x in block))
    print("random bin variance:", sum(i**len(blocks) for i in range(1, 6)), "functions")


if __name__ == "__main__":
    modes()
    random_bins()
