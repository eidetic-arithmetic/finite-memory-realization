"""Exact finite checks for the unary verifier and blind memory examples."""

from fractions import Fraction as Q
from itertools import product
from math import prod


START = "start"
END = "end"
MARK = "mark"
SEPARATOR = "separator"
# Source state, target state, counter increments, emitted bit.
INSTRUCTIONS = {
    "push": ("initial", "middle", (1, 0), 1),
    "write": ("middle", "final", (-1, 1), 1),
    "halt": ("final", None, (0, 0), None),
}
TOKENS = (START, END, MARK, SEPARATOR, *INSTRUCTIONS)
TOKEN_CODES = {token: f"{i:03b}" for i, token in enumerate(TOKENS)}


def to_bits(records):
    tokens = [START]
    for instruction, counts in records:
        tokens.append(instruction)
        for count in counts:
            tokens.extend([MARK] * count)
            tokens.append(SEPARATOR)
    tokens.append(END)
    return "".join(TOKEN_CODES[token] for token in tokens)


def read_trial(bits):
    """Decode a complete toy trial, rejecting bad tags, guards and syntax."""
    reverse_codes = {code: token for token, code in TOKEN_CODES.items()}
    if len(bits) % 3:
        return None
    tokens = [reverse_codes.get(bits[i:i + 3]) for i in range(0, len(bits), 3)]
    if tokens[:1] != [START] or tokens[-1:] != [END]:
        return None
    cursor = 1
    state = "initial"
    records = []
    emitted = []
    while state is not None:
        if tokens[cursor] not in INSTRUCTIONS:
            return None
        instruction = tokens[cursor]
        source, target, changes, bit = INSTRUCTIONS[instruction]
        if source != state:
            return None
        cursor += 1
        counts = []
        for _ in range(2):
            count = 0
            while tokens[cursor] == MARK:
                cursor += 1
                count += 1
            if tokens[cursor] != SEPARATOR:
                return None
            cursor += 1
            counts.append(count)
        # The first two toy instructions require counter one to be nonzero.
        if target is not None and counts[0] == 0:
            return None
        records.append((tuple(counts), changes, target))
        if bit is not None:
            emitted.append(bit)
        state = target
    if cursor != len(tokens) - 1 or len(emitted) != 2:
        return None
    return records, emitted


def read_comparison_lengths(records, code):
    comparisons = [(code, records[0][0][0])]
    for (counts, changes, _), (following, _, _) in zip(records, records[1:]):
        comparisons.extend(
            (old + max(change, 0), new + max(-change, 0))
            for old, change, new in zip(counts, changes, following)
        )
    return comparisons


def factor_probabilities(base, comparisons):
    first = prod(base ** (-left - right) for left, right in comparisons)
    second = prod((base ** (-2 * left) + base ** (-2 * right)) / 2
                  for left, right in comparisons)
    return first, second


def streaming_charges(records, code, choices=None):
    """Charge the same scanned marks to all incoming and outgoing ties."""
    slots = 1 + 2 * (len(records) - 1)
    if choices is None:
        weights = [(1, 1)] * slots
    else:
        weights = [(2, 0) if side == 0 else (0, 2) for side in choices]
    charge = weights[0][0] * code
    for time, (counts, changes, _) in enumerate(records):
        for counter, count in enumerate(counts):
            incoming = 1 + 2 * (time - 1) + counter
            outgoing = 1 + 2 * time + counter
            if time > 0:
                offset = max(-records[time - 1][1][counter], 0)
                charge += weights[incoming][1] * (count + offset)
            elif counter == 0:
                charge += weights[0][1] * count
            if time < len(records) - 1:
                charge += weights[outgoing][0] * (count + max(changes[counter], 0))
    return charge


def decode_mean(digits):
    def outcome(coins):
        return next((bit for bit, coin in zip(digits, coins) if coin), 0)

    return Q(sum(outcome(coins) for coins in product((0, 1), repeat=len(digits))),
             2 ** len(digits))


def check_decoder():
    count = 0
    for length in range(9):
        for digits in product((0, 1), repeat=length):
            assert decode_mean(digits) == sum(Q(digit, 2 ** index)
                                               for index, digit in enumerate(digits, 1))
            count += 1
    return count


def check_trials():
    base, bias = Q(55, 2), Q(3, 4)
    radius = Q(3, 4)
    terminal_cap = Q(2, 3)
    upper_value = Q(1, 3)
    assert bias + (1 - bias) * base / 2 >= max(2 / radius, 2 * terminal_cap / upper_value)
    good = (("push", (2, 1)), ("write", (3, 1)), ("halt", (2, 2)))
    good_bits = to_bits(good)
    assert read_trial(good_bits) is not None
    assert all(read_trial(good_bits[:i]) is None for i in range(len(good_bits)))
    assert read_trial(good_bits[:3] + "111" + good_bits[6:]) is None
    assert read_trial(to_bits((("write", (3, 1)), ("halt", (3, 2))))) is None
    assert read_trial(to_bits((("push", (0, 1)), *good[1:]))) is None

    checked = correct_count = 0
    for counts in product(range(4), repeat=6):
        records = tuple((tag, counts[i:i + 2])
                        for i, tag in zip((0, 2, 4), ("push", "write", "halt")))
        decoded = read_trial(to_bits(records))
        if decoded is None:
            continue
        parsed, digits = decoded
        comparisons = read_comparison_lengths(parsed, code=2)
        first, second = factor_probabilities(base, comparisons)
        assert base ** (-streaming_charges(parsed, 2)) == first
        all_choices = list(product((0, 1), repeat=len(comparisons)))
        explicit = sum(base ** (-streaming_charges(parsed, 2, choices))
                       for choices in all_choices) / len(all_choices)
        assert explicit == second
        correct = records[0][1][0] == 2 and all(
            tuple(old + delta for old, delta in zip(parsed[i][0], parsed[i][1]))
            == parsed[i + 1][0] for i in range(len(parsed) - 1)
        )
        stop = bias * first + (1 - bias) * second
        bit_mean = decode_mean(digits)
        vector_coordinate = bias * first * (2 * bit_mean - 1) / (bias * stop)
        win = first * terminal_cap * bit_mean / stop
        if correct:
            assert first == second
            assert vector_coordinate == 2 * bit_mean - 1
            assert win == terminal_cap * bit_mean
            correct_count += 1
        else:
            assert second / first >= base / 2
            assert abs(vector_coordinate) <= radius / 2
            assert 0 <= win <= upper_value / 2
        checked += 1
    assert correct_count > 0
    return checked, correct_count


def check_rational_decoder():
    pairs = 0
    for numerator in range(-10, 11):
        for denominator in range(max(1, abs(numerator) + 1), 12):
            scale = 2 ** (denominator + abs(numerator)).bit_length()
            p = Q(denominator + numerator, scale)
            q = Q(denominator - numerator, scale)
            assert 0 < p < 1 and 0 < q < 1
            survival = (p + q) / 2
            assert (p - q) / (2 * survival) == Q(numerator, denominator)
            for first, second in ((Q(1, 8), Q(1, 8)), (Q(1, 81), Q(1, 3))):
                stop = (first + second) * survival / 2
                mean = (first * (p - q) / 2) / stop
                assert mean == Q(numerator, denominator) * 2 * first / (first + second)
            pairs += 1
    return pairs


def check_restarts():
    baseline = Q(2, 5)
    stops = (Q(1, 7), Q(2, 9), Q(1, 8), Q(1, 3))
    means = (Q(1, 4), Q(2, 7), Q(3, 8), Q(4, 9))
    live = Q(1)
    contributions = []
    for probability, payoff in zip(stops, means):
        contributions.append(live * probability * payoff)
        live *= 1 - probability
    # An unfinished trial pays only the default on its remaining mass.
    forward = sum(contributions, live * baseline)
    backward = baseline
    for probability, payoff in reversed(tuple(zip(stops, means))):
        backward = probability * payoff + (1 - probability) * backward
    assert forward == backward
    assert min((*means, baseline)) <= forward <= max((*means, baseline))
    # A word of one repeating trial converges to its conditional mean.
    probability, payoff = stops[0], means[0]
    for repeats in range(15):
        partial = sum((1 - probability) ** n * probability * payoff for n in range(repeats))
        assert partial + (1 - probability) ** repeats * baseline == (
            payoff + (1 - probability) ** repeats * (baseline - payoff)
        )


def check_fixed_memory():
    # Stay live in state 0 on 0, enter state 1 on 1, then win iff next bit is 0.
    for p in (Q(0), Q(1, 100), Q(1, 2), Q(3, 4), Q(1)):
        for z in (Q(0), Q(1, 2), Q(7, 8), Q(99, 100)):
            resolvent = p * (1 - p) * z / (1 - (1 - p) * z)
            for length in range(8):
                truncated = sum(p * (1 - p) ** (n + 1) * z ** (n + 1)
                                for n in range(length))
                tail = ((1 - p) * z) ** length * resolvent
                assert resolvent == truncated + tail
        undiscounted = Q(0) if p == 0 else p * (1 - p) / (1 - (1 - p))
        assert undiscounted == (0 if p == 0 else 1 - p)
        assert undiscounted < 1


if __name__ == "__main__":
    trials, correct = check_trials()
    decoded = check_decoder()
    ratios = check_rational_decoder()
    check_restarts()
    check_fixed_memory()
    print(f"Checked {trials} well-formed binary transcripts ({correct} correct), "
          f"{decoded} digit strings, {ratios} rational decoders, restarts, and the memory resolvent.")
