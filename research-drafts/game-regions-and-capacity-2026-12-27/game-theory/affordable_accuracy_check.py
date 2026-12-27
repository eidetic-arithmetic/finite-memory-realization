"""Exact checks for the marker rules and the affordable-accuracy reductions."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
import random


def weight(index):
    return Q(1, 4 ** (index + 1))


def sublists(size):
    for length in range(size + 1):
        yield from map(frozenset, combinations(range(size), length))


def maximal_face_lists(size):
    subsets = tuple(sublists(size))
    for count in range(1, len(subsets) + 1):
        for faces in combinations(subsets, count):
            if all(not (left < right) for left in faces for right in faces):
                yield faces


@dataclass(frozen=True)
class ColourMarker:
    priority: int
    threshold: int
    colour: int


def colour_entries(stages, colour_count):
    active = {}
    entries = {}
    for stage, arrivals in enumerate(stages, 1):
        priority = 0
        while priority in active:
            priority += 1
        active[priority] = ColourMarker(priority, stage, priority % colour_count)
        for index in arrivals:
            assert index not in entries
            covering = sorted((marker for marker in active.values()
                               if marker.threshold >= index), key=lambda marker: marker.priority)
            colour = covering[0].colour if covering else 0
            entries[index] = (stage, colour)
            for marker in covering[1:]:
                if marker.colour != colour:
                    del active[marker.priority]
    return tuple(active.values()), entries


def arrivals_for(seed, stage_count=76, index_count=75):
    generator = random.Random(seed)
    stages = [[] for _ in range(stage_count)]
    for index in range(index_count):
        if generator.randrange(4) != 0:
            stages[generator.randrange(stage_count)].append(index)
    for stage in stages:
        generator.shuffle(stage)
    return stages


def check_coloured_faces():
    checked_stages = 0
    checked_contributions = 0
    size = 3
    for faces in maximal_face_lists(size):
        for seed in range(8):
            permanent, entries = colour_entries(arrivals_for(seed), len(faces))
            for marker in permanent:
                later = {index: colour for index, (stage, colour) in entries.items()
                         if stage > marker.threshold}
                assert all(colour == marker.colour for index, colour in later.items()
                           if index <= marker.threshold)
                for coordinate in faces[marker.colour]:
                    remaining = sum(weight(index) for index, colour in later.items()
                                    if coordinate not in faces[colour])
                    assert remaining <= weight(marker.threshold) / 3
                checked_stages += 1
            for selected in sublists(size):
                if any(selected <= face for face in faces):
                    continue
                for index, (_, colour) in entries.items():
                    charged = selected - faces[colour]
                    prices = {coordinate: Q(coordinate + 2, 13) for coordinate in selected}
                    assert charged
                    assert sum(prices[coordinate] * weight(index) for coordinate in charged) >= (
                        min(prices.values()) * weight(index)
                    )
                    checked_contributions += 1
    return checked_stages, checked_contributions


def code_halting_markers(stages):
    active = {}
    halted = set()
    used_max = -1
    coded = set()
    history = []
    for stage, arrivals in enumerate(stages, 1):
        for index in arrivals:
            halted.add(index)
            for position in tuple(active):
                if position >= index:
                    coded.add(active.pop(position)[0])
        index = 0
        while index in halted or index in active:
            index += 1
        used_max = max(used_max, stage) + 1
        active[index] = (used_max, stage)
        history.append((halted.copy(), active.copy(), coded.copy()))
    return history


def check_same_degree_example():
    comparisons = 0
    for seed in range(12):
        stages = arrivals_for(seed, stage_count=180, index_count=45) + [[] for _ in range(90)]
        history = code_halting_markers(stages)
        final_halts, final_markers, final_code = history[-1]
        for index in range(45):
            answers = []
            for halted, markers, _ in history:
                if index in halted:
                    answers.append(True)
                    break
                if index in markers and markers[index][0] not in final_code:
                    answers.append(False)
                    break
            assert answers == [index in final_halts]
            comparisons += 1
        for marker, stage in final_markers.values():
            assert marker > stage
            new_code = final_code - history[stage - 1][2]
            assert all(index > stage for index in new_code)
            assert sum(weight(index) for index in new_code) <= weight(stage) / 3
            comparisons += 1
    return comparisons


def check_precision_shifts():
    checked = 0
    for k in range(1, 17):
        a_gap = Q(1, 2 ** k) * Q(5, 7)
        rationalization_gap = Q(1, 2 ** (k + 1))
        assert a_gap + rationalization_gap < Q(1, 2 ** (k - 1))
        for deficits in product((Q(0), Q(1, 11), Q(1, 2)), repeat=3):
            prices = (Q(1, 13), Q(3, 5), Q(8, 11))
            unweighted = sum(deficits)
            weighted = sum(price * gap for price, gap in zip(prices, deficits, strict=True))
            assert min(prices) * unweighted <= weighted <= max(prices) * unweighted
            checked += 1
        for score_norm in (1, 4, 17):
            for entropy in (0, 1, 5):
                log2_dimension = 2 * score_norm ** 2 * 4 ** k * (entropy + 1) + 1
                # Use log 2 > 1/2, then square the target error.
                upper_squared_error = Q(2 * score_norm ** 2 * entropy, log2_dimension)
                assert upper_squared_error < Q(1, 4 ** k)
                checked += 1
    return checked


def check_relaxation_tradeoff():
    vertices = ((Q(0), Q(0)), (Q(1), Q(0)), (Q(0), Q(1)), (Q(1), Q(1)),
                (Q(9, 8), Q(3, 4)))
    assert max(x for x, y in vertices) == Q(9, 8)
    assert max(x + y for x, y in vertices) == 2


if __name__ == "__main__":
    stages, contributions = check_coloured_faces()
    same_degree = check_same_degree_example()
    shifts = check_precision_shifts()
    check_relaxation_tradeoff()
    print(f"Checked {stages} surviving marker stages, {contributions} bad-sublist contributions, "
          f"{same_degree} coding cases, {shifts} precision inequalities, and the relaxation tradeoff.")
