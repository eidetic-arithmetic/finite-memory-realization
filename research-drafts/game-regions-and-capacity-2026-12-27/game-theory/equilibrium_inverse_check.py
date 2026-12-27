"""Finite exact checks for The inverse problem for entire equilibrium sets."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product


def rank(rows):
    echelon = {}
    for row in rows:
        v = list(map(Q, row))
        for j in range(len(v)):
            a = v[j]
            if not a:
                continue
            if j in echelon:
                v = [x - a * y for x, y in zip(v, echelon[j])]
            else:
                echelon[j] = [x / a for x in v]
                break
    return len(echelon)


def sidon(m, total):
    nums = [0, total]
    while len(nums) < m:
        forbidden = set(nums)
        forbidden.update(a + b - c for a, b, c in product(nums, repeat=3))
        forbidden.update((a+b)//2 for a, b in product(nums, repeat=2)
                         if (a+b) % 2 == 0)
        nums.append(next(x for x in range(total+1) if x not in forbidden))
    sums = [a+b for a, b in combinations_with_replacement(nums, 2)]
    assert len(set(sums)) == len(sums)
    return sorted(nums)


def split(counts, k):
    """Assign two atoms of each denomination to three requested masses."""
    which = []
    for j in range(k):
        odd = [i for i, a in enumerate(counts) if a % 2]
        if not odd:
            odd = [next(i for i, a in enumerate(counts) if a >= 2)] * 2
        assert len(odd) == 2
        for i in odd:
            counts[i] -= 1
        assert all(a >= 0 and a % 2 == 0 for a in counts)
        counts = [a//2 for a in counts]
        which.extend(odd)
    assert not any(counts)
    return which


def check_exact_gap(m):
    k = (2*m**3+1).bit_length()
    weights = [2**j for j in range(k) for _ in range(2)]
    total = sum(weights)
    assert total > 4*m**3
    pts = sidon(m, total)
    gram = [[total-2*abs(p-q) for q in pts] for p in pts]
    assert rank(gram) == m-1
    # Subtract the signature of the mean at each anchor. The residual
    # is the covariance of nested signs, with rank m - 2.
    means = [2*p-total for p in pts]
    cov = [[total*z-x*y for z, y in zip(row, means)]
           for row, x in zip(gram, means)]
    assert rank(cov) == m-2
    for p, q in combinations_with_replacement(pts, 2):
        groups = split([p, q-p, total-q], k)
        mid = [1-g for g in groups]
        assert sum(w*t for w, t in zip(weights, mid)) == p+q-total
        assert sum(w*t*t for w, t in zip(weights, mid)) == total-(q-p)
        assert sum(w*abs(t) for w, t in zip(weights, mid)) == total-(q-p)
    return (m-1, 2*k)


PAY = (((3, 1), (0, 0)), ((0, 0), (1, 3)))
# Two pure equilibria, the independent mixed equilibrium, and an
# asymmetric correlated recommendation on the two diagonal outcomes.
LAWS = [
    (1, 0, 0, 0),
    (0, 0, 0, 1),
    (Q(3, 16), Q(9, 16), Q(1, 16), Q(3, 16)),
    (Q(3, 5), 0, 0, Q(2, 5)),
]
ACTIONS = list(product(range(2), repeat=2))


def payoff(i, j):
    """Use constants -1 and -2. Identical nonnegative names share a draw."""
    def marginal(k, player):
        if k < 0:
            return -k-1
        return sum(a[player]*p for a, p in zip(ACTIONS, LAWS[k]))
    if i == j and i >= 0:
        law = LAWS[i]
    else:
        r, s = marginal(i, 0), marginal(j, 1)
        law = ((1-r)*(1-s), (1-r)*s, r*(1-s), r*s)
    return tuple(sum(p*PAY[x][y][l] for p, (x, y) in zip(law, ACTIONS))
                 for l in range(2))


def check_common_uniform():
    # Partition a common uniform variable by the cumulative weights.
    labels = list(combinations_with_replacement(range(len(LAWS)), 5))
    names = labels + [(-1,)*5, (-2,)*5]
    values = {(i, j): tuple(sum(Q(payoff(a, b)[p], 5)
                              for a, b in zip(i, j)) for p in range(2))
              for i, j in product(names, repeat=2)}
    for i in labels:
        a, b = values[i, i]
        assert all(values[j, i][0] <= a and values[i, j][1] <= b
                   for j in names)
    return len(labels)


def check_switch_necessity():
    # Fair paired signs give zero gain against constants for the column,
    # but reusing a sign across distinct targets permits a profitable switch.
    r, s = Q(5, 4), Q(7, 4)
    own = -r*r
    assert own + (r-s)**2 > own
    assert sum(own + b*(r-s)**2 for b in (-1, 1))/2 == own


if __name__ == "__main__":
    sizes = [check_exact_gap(m) for m in (2, 3, 8, 24, 64)]
    assert sizes[-1][0] > sizes[-1][1]
    print("Exact dimension and inclusion upper bound", sizes)
    print("Coarse recommendations checked on a common seed", check_common_uniform())
    check_switch_necessity()
