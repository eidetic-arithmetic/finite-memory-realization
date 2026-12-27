"""Exact checks on one visible coordinate of the controlled-Fourier gate."""
from collections import Counter
from itertools import product
from math import comb


P = 7
CONTROL = (0, 1)
FIELD = range(P)


def crossing_gate():
    """Map each basis pair to its image pair and seventh-root exponent."""
    return {
        (x, y): (((x + y) % P, (x - y) % P), x**5 * y % P)
        for x, y in product(FIELD, repeat=2)
    }


def bob_transpose(gate):
    return {
        (x, v): ((u, y), phase)
        for (x, y), ((u, v), phase) in gate.items()
    }


def inverse(gate):
    return {target: (source, -phase % P) for source, (target, phase) in gate.items()}


def alice_fourier(pair, enabled, sign=1):
    """Pair labels and Fourier exponents, omitting the common modulus."""
    x, y = pair
    if enabled:
        return tuple(((u, y), sign * u * x % P) for u in FIELD)
    return ((pair, 0),)


def column_formula(column, gate, transpose_controls):
    """The direct controlled formula, before or after transposing Bob."""
    b, x0, y0, x1, y1 = column
    result = {}
    for a in CONTROL:
        first_control, second_control = (b, a) if transpose_controls else (a, b)
        for first_pair, first_phase in alice_fourier((x0, y0), first_control):
            first_output, crossing_phase = gate[first_pair]
            second_pair, second_crossing = gate[x1, y1]
            for second_output, second_phase in alice_fourier(
                second_pair, second_control, sign=-1
            ):
                row = (a, *first_output, *second_output)
                phase = (first_phase + crossing_phase + second_crossing + second_phase) % P
                assert row not in result
                # Modulus is 2^(-1/2) P^(-(a+b)/2).
                result[row] = ((-1)**(a * b), phase, a + b)
    return result


def conjugated_first_fourier(pair, enabled, gate, inverse_gate):
    """The first-half block L=R W R^dagger."""
    initial_pair, inverse_phase = inverse_gate[pair]
    for preimage, fourier_phase in alice_fourier(initial_pair, enabled):
        output, gate_phase = gate[preimage]
        yield output, (inverse_phase + fourier_phase + gate_phase) % P


def factored_column(column, gate, inverse_gate, transpose_controls):
    """Apply the block-diagonal gates on either side of the binary Fourier."""
    b, x0, y0, x1, y1 = column
    first_pair, first_crossing = gate[x0, y0]
    second_pair, second_crossing = gate[x1, y1]
    result = {}
    for a in CONTROL:
        left_fourier, right_fourier = (b, a) if transpose_controls else (a, b)
        for first_output, first_phase in conjugated_first_fourier(
            first_pair, left_fourier, gate, inverse_gate
        ):
            for second_output, second_phase in alice_fourier(
                second_pair, right_fourier, sign=-1
            ):
                row = (a, *first_output, *second_output)
                phase = (first_crossing + second_crossing + first_phase + second_phase) % P
                assert row not in result
                result[row] = ((-1)**(a * b), phase, a + b)
    return result


def check_visible_gate():
    gate = crossing_gate()
    transposed = bob_transpose(gate)
    assert len(gate) == len(transposed) == P**2
    for x, y in product(FIELD, repeat=2):
        assert transposed[x, y] == (
            ((2 * x - y) % P, (x - y) % P),
            x**5 * (x - y) % P,
        )
    assert len(inverse(gate)) == len(inverse(transposed)) == P**2

    # Orthogonality of the Fourier rows by exact character sums.
    for difference in range(1, P):
        assert Counter(difference * v % P for v in FIELD) == Counter(FIELD)
    assert sum((-1)**v for v in CONTROL) == 0
    return gate, transposed


def check_controlled_gate():
    gate, transposed_gate = check_visible_gate()
    inverse_gate = inverse(gate)
    inverse_transposed_gate = inverse(transposed_gate)
    indices = tuple(product(CONTROL, FIELD, FIELD, FIELD, FIELD))
    transposed_columns = {column: {} for column in indices}
    checked_entries = 0
    for column in indices:
        entries = column_formula(column, gate, transpose_controls=False)
        assert entries == factored_column(column, gate, inverse_gate, False)
        b, x0, y0, x1, y1 = column
        for (a, u0, v0, u1, v1), coefficient in entries.items():
            new_column = (a, x0, v0, x1, v1)
            new_row = (b, u0, y0, u1, y1)
            assert new_row not in transposed_columns[new_column]
            transposed_columns[new_column][new_row] = coefficient
            checked_entries += 1
    for column, entries in transposed_columns.items():
        assert entries == column_formula(column, transposed_gate, True)
        assert entries == factored_column(
            column, transposed_gate, inverse_transposed_gate, True
        )
    return len(indices), checked_entries


def check_amplification_data():
    # exp(h_2(1/16)) / sqrt(2) < 19/20, proved by taking 16th powers.
    assert 16**16 * 20**16 < 15**15 * 19**16 * 2**8
    # 2^(m/100) (19/20)^(m/4) decays, certified at m=100.
    assert 2 * 19**25 < 20**25
    assert 2 * sum(comb(100, weight) for weight in range(25)) < 2**100

    # For clocks of these orders, roots paired at distance k/2 cancel.
    for k in (2, 4, 8):
        for shift in range(1, k):
            counts = Counter(shift * j % k for j in range(k))
            assert all(counts[j] == counts[j + k // 2] for j in range(k // 2))


if __name__ == "__main__":
    columns, entries = check_controlled_gate()
    check_amplification_data()
    print(f"Verified {columns} columns and {entries} nonzero entries in both gate factorizations.")
    print("Verified the finite amplification inequalities and clock cancellations.")
