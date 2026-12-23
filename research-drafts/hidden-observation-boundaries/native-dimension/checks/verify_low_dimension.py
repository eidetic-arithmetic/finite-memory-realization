"""Exact low-dimensional receiver certificates (Python standard library only).

All arithmetic is rational.  The final equivalence check spans the reachable
space of the cross-multiplied comparison automaton, so it certifies every word,
not a bounded collection of sampled histories.
"""
from fractions import Fraction as Q
from itertools import product
import json


def matrix(rows):
    return [[Q(x) for x in row] for row in rows]


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def rowmul(x, a):
    return [sum((x[i] * a[i][j] for i in range(len(x))), Q(0))
            for j in range(len(a[0]))]


def matmul(a, b):
    return [rowmul(row, b) for row in a]


def colmul(a, v):
    return [sum((p * q for p, q in zip(row, v)), Q(0)) for row in a]


def transpose(a):
    return [list(row) for row in zip(*a)]


def kron(a, b):
    return [[x * y for x in ra for y in rb] for ra in a for rb in b]


def direct(a, b):
    return ([row + [Q(0)] * len(b[0]) for row in a]
            + [[Q(0)] * len(a[0]) + row for row in b])


class Span:
    """Incremental exact row span, with normalized echelon basis."""
    def __init__(self):
        self.basis = {}

    def add(self, vector):
        v = list(vector)
        for pivot in sorted(self.basis):
            if v[pivot]:
                c = v[pivot]
                v = [x - c * y for x, y in zip(v, self.basis[pivot])]
        pivot = next((i for i, x in enumerate(v) if x), None)
        if pivot is None:
            return False
        c = v[pivot]
        self.basis[pivot] = [x / c for x in v]
        return True

    def __len__(self):
        return len(self.basis)


def probability_row(row):
    return all(x >= 0 for x in row) and sum(row) == 1


def kernel(a):
    return all(all(x >= 0 for x in row) and sum(row) <= 1 for row in a)


def likelihood_basis(matrices):
    """Basis of V=span{M_w 1}; closes under left multiplication."""
    n = len(next(iter(matrices.values())))
    basis = [[Q(1)] * n]
    span = Span()
    assert span.add(basis[0])
    index = 0
    while index < len(basis):
        v = basis[index]
        index += 1
        for a in matrices.values():
            image = colmul(a, v)
            if span.add(image):
                basis.append(image)
    return basis


def likelihood_quotient(matrices, prior):
    """Exact positive quotient for likelihood-column dimension one or two.

    Returns K, B_a, q, R, and selected original rows.  They obey
    M_a K=K B_a, K1=1, q=prior K, and f_original=f_quotient R.
    In dimension two the reverse readout is a positive scaling of the
    selected original posterior coordinates.
    """
    assert probability_row(prior) and min(prior) > 0
    assert all(kernel(a) for a in matrices.values())
    basis = likelihood_basis(matrices)
    n, d = len(prior), len(basis)
    if d == 1:
        k = [[Q(1)] for _ in prior]
        selected = [0]
    elif d == 2:
        t = basis[1]
        low, high = min(t), max(t)
        assert low < high
        selected = [t.index(low), t.index(high)]
        k = [[(high - x) / (high - low), (x - low) / (high - low)]
             for x in t]
    else:
        raise ValueError(f"Likelihood dimension {d} is outside this theorem")
    assert all(probability_row(row) for row in k)
    q = rowmul(prior, k)
    assert probability_row(q) and min(q) > 0
    reduced = {}
    for letter, a in matrices.items():
        ak = matmul(a, k)
        b = [ak[i] for i in selected]
        assert kernel(b)
        assert ak == matmul(k, b)
        reduced[letter] = b
    lift = [[prior[i] * k[i][j] / q[j] for i in range(n)]
            for j in range(d)]
    assert all(probability_row(row) for row in lift)
    for j, i in enumerate(selected):
        assert k[i] == eye(d)[j]
    return {
        "dimension": d, "K": k, "matrices": reduced, "prior": q,
        "lift": lift, "selected": selected,
        "reverse_scale": [q[j] / prior[i] for j, i in enumerate(selected)],
    }


def common_left_receiver(matrices, prior):
    """Four-state receiver for a two-state plant with common left prior.

    Vertices have fixed column masses equal to prior.  At each updated
    vertex independent choices of an initial label for each column give
    exact barycentric transition probabilities.
    """
    assert len(prior) == 2 and min(prior) > 0
    choices = list(product(range(2), repeat=2))
    vertices = [
        [[prior[j] if choice[j] == i else Q(0) for j in range(2)]
         for i in range(2)] for choice in choices]
    transitions = {}
    for letter, a in matrices.items():
        pa = rowmul(prior, a)
        scale = sum(pa)
        assert scale > 0 and pa == [scale * x for x in prior]
        normalized = [[x / scale for x in row] for row in a]
        rows = []
        for v in vertices:
            y = matmul(v, normalized)
            weights = [
                (y[choice[0]][0] / prior[0])
                * (y[choice[1]][1] / prior[1]) for choice in choices]
            assert probability_row(weights)
            barycenter = [[sum(weights[s] * vertices[s][i][j]
                                for s in range(4))
                           for j in range(2)] for i in range(2)]
            assert barycenter == y
            rows.append(weights)
        transitions[letter] = rows
    initial = [Q(choice == (0, 1)) for choice in choices]
    readout = [[sum(row) for row in v] for v in vertices]
    assert all(probability_row(row) for row in readout)
    return initial, transitions, readout


def certify_receiver(matrices, prior, initial, transitions, readout):
    """Certifies D(w) fhat_i(w)=prior_i (M_w1)_i on every word."""
    n, b = len(prior), len(initial)
    assert probability_row(prior) and probability_row(initial)
    assert set(matrices) == set(transitions)
    assert all(kernel(a) for a in matrices.values())
    assert all(all(probability_row(row) for row in t)
               for t in transitions.values())
    assert len(readout) == b
    assert all(len(row) == n and probability_row(row) for row in readout)
    comparisons = {
        letter: direct(kron(a, transitions[letter]), a)
        for letter, a in matrices.items()}
    ranks = []
    for output in range(n):
        start = ([p * r for p in prior for r in initial]
                 + [-prior[i] if i == output else Q(0) for i in range(n)])
        final = ([readout[j][output] for _ in range(n) for j in range(b)]
                 + [Q(1)] * n)
        span = Span()
        span.add(start)
        frontier, index = [start], 0
        while index < len(frontier):
            row = frontier[index]
            index += 1
            assert sum(x * y for x, y in zip(row, final)) == 0
            for a in comparisons.values():
                image = rowmul(row, a)
                if span.add(image):
                    frontier.append(image)
        ranks.append(len(span))
    return {"native_states": n, "receiver_states": b,
            "comparison_dimension": n * b + n,
            "reachable_comparison_ranks": ranks,
            "all_word_equivalence": True}


def interval_receiver(updates, t0, lower, upper, readout_constant, readout_slope):
    """Exact two-state implementation of a rational invariant interval."""
    t0, lower, upper = Q(t0), Q(lower), Q(upper)
    assert lower < upper and lower <= t0 <= upper
    outputs = [[c + d * t for c, d in zip(readout_constant, readout_slope)]
               for t in (lower, upper)]
    assert all(probability_row(row) for row in outputs)
    transitions = {}
    for letter, (a, b) in updates.items():
        rows = []
        for t in (lower, upper):
            image = a * t + b
            p = (image - lower) / (upper - lower)
            assert 0 <= p <= 1
            rows.append([1 - p, p])
        transitions[letter] = rows
    p0 = (t0 - lower) / (upper - lower)
    return [1 - p0, p0], transitions, outputs


def run():
    # Five native states, including nontrivial fuzzy rows, reduce exactly to two.
    core = {
        "A": matrix([[Q(1, 2), Q(1, 4)], [Q(1, 8), Q(3, 8)]]),
        "B": matrix([[Q(1, 4), Q(1, 8)], [Q(1, 4), Q(3, 8)]]),
    }
    seed_k = [[1 - Q(j, 4), Q(j, 4)] for j in range(5)]
    embed = [[Q(1), Q(0), Q(0), Q(0), Q(0)],
             [Q(0), Q(0), Q(0), Q(0), Q(1)]]
    native = {a: matmul(matmul(seed_k, b), embed) for a, b in core.items()}
    prior = [Q(1, 5)] * 5
    quotient = likelihood_quotient(native, prior)
    initial, transitions, coarse_readout = common_left_receiver(
        quotient["matrices"], quotient["prior"])
    lifted_readout = matmul(coarse_readout, quotient["lift"])
    fuzzy_certificate = certify_receiver(
        native, prior, initial, transitions, lifted_readout)
    fuzzy_certificate["likelihood_dimension"] = quotient["dimension"]
    fuzzy_certificate["quotient"] = quotient

    # Sparse rank-two unary plant: third native state is killed at first read.
    unary = {"a": [row + [Q(0)] for row in core["A"]]
             + [[Q(0), Q(0), Q(0)]]}
    unary_prior = [Q(1, 3)] * 3
    unary_initial = [Q(1), Q(0), Q(0)]
    q = Q(2, 5)
    unary_transitions = {"a": [[Q(0), q, 1-q],
                                [Q(0), q, 1-q],
                                [Q(0), Q(0), Q(1)]]}
    unary_readout = [unary_prior, [Q(1, 2), Q(1, 2), Q(0)],
                     [Q(2, 3), Q(1, 3), Q(0)]]
    unary_certificate = certify_receiver(
        unary, unary_prior, unary_initial, unary_transitions, unary_readout)

    # Two affine continuation controls share the invariant interval [-1,1].
    interval = interval_receiver(
        {"a": (Q(1, 2), Q(1, 3)), "b": (Q(-1, 3), Q(1, 5))},
        Q(0), Q(-1), Q(1), [Q(1, 2), Q(1, 2)], [Q(1, 4), Q(-1, 4)])

    # One-dimensional likelihood space gives a constant posterior.
    equal_survival = {"a": matrix([[Q(1, 4), Q(1, 4)],
                                    [Q(1, 8), Q(3, 8)]])}
    constant_quotient = likelihood_quotient(equal_survival, [Q(2, 3), Q(1, 3)])
    assert constant_quotient["dimension"] == 1
    constant_certificate = certify_receiver(
        equal_survival, [Q(2, 3), Q(1, 3)], [Q(1)], {"a": [[Q(1)]]},
        [[Q(2, 3), Q(1, 3)]])

    return {"arithmetic": "exact fractions; no numerical tolerance",
            "five_state_fuzzy_quotient": fuzzy_certificate,
            "unary_three_state_example": unary_certificate,
            "residual_interval_receiver": {
                "initial": interval[0], "transitions": interval[1],
                "readout": interval[2]},
            "one_dimensional_likelihood_example": constant_certificate}


if __name__ == "__main__":
    print(json.dumps(run(), default=str, indent=2))
