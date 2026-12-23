#!/usr/bin/env python3
"""Exact all-word certificate for the signed contraction-clock construction.

Only Python's standard library is required.  The example includes an
interior zero before buffering and a zero at the attracting parameter.
It compares the resulting categorical stochastic machine against the
four-dimensional monomial realization by reachable-span annihilation.
"""

from collections import deque
from fractions import Fraction as F
from math import comb
import json


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), F(0))


def evaluate(p, x):
    return sum((a * x**j for j, a in enumerate(p)), F(0))


def bernstein_coefficients(p, degree):
    """Coefficients on [0,1] from ordinary power coefficients."""
    return [sum((p[j] * F(comb(k, j), comb(degree, j))
                 for j in range(min(k, len(p) - 1) + 1)), F(0))
            for k in range(degree + 1)]


def binomial_row(k, p, length):
    return [F(comb(k, j)) * p**j * (1 - p)**(k - j)
            if j <= k else F(0) for j in range(length)]


def stochastic(matrix):
    return all(all(x >= 0 for x in row) and sum(row) == 1 for row in matrix)


def reachable_basis(initial, transitions):
    pivots = {}
    queue = deque()

    def insert(vector):
        vector = [F(x) for x in vector]
        for pivot in sorted(pivots):
            coefficient = vector[pivot]
            if coefficient:
                vector = [x - coefficient * y
                          for x, y in zip(vector, pivots[pivot])]
        nonzero = next((j for j, x in enumerate(vector) if x), None)
        if nonzero is None:
            return
        pivot_value = vector[nonzero]
        vector = [x / pivot_value for x in vector]
        pivots[nonzero] = vector
        queue.append(vector)

    insert(initial)
    while queue:
        vector = queue.popleft()
        for matrix in transitions.values():
            insert([sum((vector[i] * matrix[i][j]
                         for i in range(len(vector))), F(0))
                    for j in range(len(vector))])
    return list(pivots.values())


def main():
    # P1=(u-1/2)^2/4 has a genuine interior zero at u=1/2.
    # P2=u^2(1-u/2)/8 has a zero at the attracting point u=0.
    outputs = [
        [F(1, 16), F(-1, 4), F(1, 4), F(0)],
        [F(0), F(0), F(1, 8), F(-1, 16)],
        [F(15, 16), F(1, 4), F(-3, 8), F(1, 16)],
    ]
    assert [sum(p[j] for p in outputs) for j in range(4)] == [1, 0, 0, 0]
    assert evaluate(outputs[0], F(1, 2)) == 0
    assert evaluate(outputs[1], F(0)) == 0
    scalings = {"a": F(1, 2), "b": F(-1, 3), "c": F(-1)}
    degree, threshold, delta = 3, 3, F(1, 8)
    signs = (1, -1)
    states = [("early", na, nb, sign)
              for na in range(threshold)
              for nb in range(threshold - na)
              for sign in signs]
    states += [("deep", k, sign)
               for k in range(degree + 1) for sign in signs]
    index = {state: i for i, state in enumerate(states)}
    size = len(states)

    bernstein = {}
    for sign in signs:
        per_coordinate = [bernstein_coefficients(
            [coefficient * (sign * delta)**j
             for j, coefficient in enumerate(p)], degree)
            for p in outputs]
        bernstein[sign] = [list(row) for row in zip(*per_coordinate)]
        assert stochastic(bernstein[sign])

    readout = []
    for state in states:
        if state[0] == "early":
            _, na, nb, sign = state
            u = sign * F(1, 2)**na * F(1, 3)**nb
            readout.append([evaluate(p, u) for p in outputs])
        else:
            _, k, sign = state
            readout.append(bernstein[sign][k])
    assert stochastic(readout)

    transitions = {}
    for letter, scaling in scalings.items():
        matrix = [[F(0) for _ in states] for _ in states]
        sign_multiplier = 1 if scaling > 0 else -1
        for i, state in enumerate(states):
            if state[0] == "early":
                _, na, nb, sign = state
                new_sign = sign * sign_multiplier
                na_new = na + int(letter == "a")
                nb_new = nb + int(letter == "b")
                if na_new + nb_new < threshold:
                    matrix[i][index[("early", na_new, nb_new, new_sign)]] = 1
                else:
                    z = F(1, 2)**na_new * F(1, 3)**nb_new / delta
                    assert 0 <= z <= 1
                    for k, probability in enumerate(binomial_row(degree, z, degree + 1)):
                        matrix[i][index[("deep", k, new_sign)]] = probability
            else:
                _, k, sign = state
                new_sign = sign * sign_multiplier
                for j, probability in enumerate(binomial_row(k, abs(scaling), degree + 1)):
                    matrix[i][index[("deep", j, new_sign)]] = probability
        assert stochastic(matrix)
        transitions[letter] = matrix

    initial = [F(0)] * size
    initial[index[("early", 0, 0, 1)]] = 1
    # Compare against alpha=(1,1,1,1), D_r=diag(1,r,r²,r³),
    # whose output columns are the power coefficients above.
    combined = {}
    for letter, matrix in transitions.items():
        block = [row + [F(0)] * 4 for row in matrix]
        for j in range(4):
            block.append([F(0)] * size +
                         [scalings[letter]**j if j == k else F(0)
                          for k in range(4)])
        combined[letter] = block
    basis = reachable_basis(initial + [F(-1)] * 4, combined)
    comparison_outputs = [
        [readout[i][answer] for i in range(size)] + outputs[answer]
        for answer in range(3)
    ]
    assert all(dot(row, output) == 0
               for row in basis for output in comparison_outputs)

    def encode(value):
        if isinstance(value, F):
            return str(value)
        if isinstance(value, dict):
            return {str(k): encode(v) for k, v in value.items()}
        if isinstance(value, (tuple, list)):
            return [encode(v) for v in value]
        return value

    result = {
        "result": "PASS",
        "arithmetic": "exact fractions; no floating-point comparisons",
        "certificate_scope": "all words, via an invariant reachable comparison span",
        "native_claim": "an independent clock lemma certificate, not a native-dimension reduction",
        "alphabet_scalings": scalings,
        "polynomial_power_coefficients": outputs,
        "strict_contraction_threshold": threshold,
        "delta": delta,
        "bernstein_degree": degree,
        "receiver_states": size,
        "comparison_dimension": size + 4,
        "comparison_reachable_rank": len(basis),
        "early_interior_zero": {"coordinate": 0, "parameter": F(1, 2)},
        "attracting_endpoint_zero": {"coordinate": 1, "parameter": F(0)},
        "deep_bernstein_readouts": bernstein,
        "receiver_state_tags": states,
        "receiver_initial_law": initial,
        "receiver_readout": readout,
        "receiver_transitions": transitions,
        "all_comparison_basis_readouts_zero": True,
    }
    print(json.dumps(encode(result), indent=2))


if __name__ == "__main__":
    main()
