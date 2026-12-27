#!/usr/bin/env python3
"""Exact checks for the calibration and signed arrays in price-continuity.tex."""

from fractions import Fraction
from itertools import product


def original(index):
    return ("original", index)


def anchor(label):
    return ("anchor", label)


def unit_vector(index):
    parameter = Fraction(index)
    denominator = 1 + parameter**2
    return ((1 - parameter**2) / denominator, 2 * parameter / denominator)


def checked_tag_game(base, sizes):
    player_count = len(sizes)
    maximizing_profile = max(base, key=lambda profile: base[profile][0])
    original_lists = tuple(tuple(map(original, range(size))) for size in sizes)
    anchor_lists = tuple(
        tuple(map(anchor, range(4 if player < 2 else 1)))
        for player in range(player_count)
    )
    strategy_lists = tuple(
        old + added for old, added in zip(original_lists, anchor_lists)
    )
    delta = Fraction(1, 16)
    radius = delta / 4
    dips = (Fraction(0), delta / 32, delta / 48, delta / 64)
    maximum_profiles = set()
    table = {}

    def reader(player):
        return 1 if player == 0 else 0

    for profile in product(*strategy_lists):
        old_profile = tuple(
            index if kind == "original" else maximizing_profile[player]
            for player, (kind, index) in enumerate(profile)
        )
        first, *rest = base[old_profile]
        original_players = [
            player for player, (kind, _) in enumerate(profile) if kind == "original"
        ]
        bonus = Fraction(0)
        if not original_players:
            row_label, column_label = profile[0][1], profile[1][1]
            dip = dips[row_label] if row_label == column_label else Fraction(0)
            bonus = delta - dip
            if not dip:
                maximum_profiles.add(profile)
        elif len(original_players) == 1:
            player = original_players[0]
            probe_player = reader(player)
            probe_index = profile[probe_player][1]
            other_players_use_zero = all(
                choice == anchor(0)
                for other, choice in enumerate(profile)
                if other not in (player, probe_player)
            )
            if probe_index in (1, 2) and other_players_use_zero:
                bonus = radius * unit_vector(profile[player][1])[probe_index - 1]

        table[profile] = (first + bonus, *rest)
        assert abs(bonus) <= delta
        if len(original_players) == player_count:
            assert table[profile] == base[old_profile]

    highest_reading = base[maximizing_profile][0] + delta
    actual_maxima = {profile for profile in table if table[profile][0] == highest_reading}
    assert actual_maxima == maximum_profiles

    def anchor_profile(row, column):
        return (anchor(row), anchor(column)) + (anchor(0),) * (player_count - 2)

    high_cells = tuple(
        (row, column)
        for row, column in product(range(4), repeat=2)
        if row != column or row == 0
    )
    four_slot_choices = tuple(product(range(4), repeat=4))
    candidates = [
        (rows, columns)
        for rows, columns in product(four_slot_choices, repeat=2)
        if all(
            table[anchor_profile(rows[row], columns[column])][0] == highest_reading
            for row, column in high_cells
        )
    ]
    for slot in range(1, 4):
        minimum = min(
            table[anchor_profile(rows[slot], columns[slot])][0]
            for rows, columns in candidates
        )
        assert minimum == highest_reading - dips[slot]
        candidates = [
            (rows, columns)
            for rows, columns in candidates
            if table[anchor_profile(rows[slot], columns[slot])][0] == minimum
        ]
    assert candidates == [(tuple(range(4)), tuple(range(4)))]

    for player, choices in enumerate(strategy_lists):
        probes = {}
        for choice in choices:
            profile = [anchor(0)] * player_count
            profile[player] = choice
            values = []
            for label in (1, 2, 3):
                profile[reader(player)] = anchor(label)
                values.append(table[tuple(profile)][0])
            probes[choice] = (values[0] - values[2], values[1] - values[2])
        for vertex in original_lists[player]:
            direction = unit_vector(vertex[1])
            assert sum(component**2 for component in direction) == 1
            scores = {
                choice: sum(a * b for a, b in zip(direction, probe))
                for choice, probe in probes.items()
            }
            assert scores[vertex] == radius
            assert all(scores[choice] < radius for choice in choices if choice != vertex)
    return table


def check_signed_identity():
    labels = (0, 1)
    seeds = tuple(product((-1, 1), repeat=len(labels)))
    sign_strategies = tuple(product((-1, 1), repeat=len(seeds)))
    base = {
        (left, right): (
            sum(Fraction(x * y, len(seeds)) for x, y in zip(lists_left, lists_right)),
        )
        for left, lists_left in enumerate(sign_strategies)
        for right, lists_right in enumerate(sign_strategies)
    }
    tagged = checked_tag_game(base, (len(sign_strategies),) * 2)
    identity_lists = tuple(
        original(sign_strategies.index(tuple(seed[label] for seed in seeds)))
        for label in labels
    )
    for row, column in product(labels, repeat=2):
        assert tagged[identity_lists[row], identity_lists[column]] == (int(row == column),)

    left = (Fraction(1), Fraction(1))
    right = (Fraction(1, 2), Fraction(1, 2))
    approximation = [left[row] * right[column] for row, column in product(labels, repeat=2)]
    maximum_error = max(abs(value - target) for value, target in zip(approximation, (1, 0, 0, 1)))
    assert maximum_error == Fraction(1, 2)
    for error in (Fraction(0), Fraction(1, 4), Fraction(499, 1000)):
        assert (1 - error) ** 2 > error**2


def check_vector_probes():
    sizes = (3, 3, 2)
    base = {
        (row, column, context): (
            Fraction((row - 1) * (column - 1) + 2 * context),
            Fraction((column + context) * (1 + row)),
        )
        for row, column, context in product(*(range(size) for size in sizes))
    }
    checked_tag_game(base, sizes)


if __name__ == "__main__":
    check_signed_identity()
    check_vector_probes()
    print("Exact signed identity, rank gap and scalar and vector calibration checks passed.")
