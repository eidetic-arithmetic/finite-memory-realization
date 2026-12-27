"""Exact finite tests of the fixed-table geometry and provisional box rules."""
from fractions import Fraction as F
from itertools import product
from random import Random


def tangent():
    tests = equal = 0
    rng = Random(88599)
    prices = [F(1, 2 ** (i + 2)) for i in range(31)]
    for d in (1, 2, 3, 6):
        for a, t in product(prices, repeat=2):
            b = a / 8
            for z in (F(0), F(1, 257), F(1)):
                for x in ([0] * d, [1] * d,
                          [F(rng.randrange(19), 18) for _ in range(d)]):
                    point = [b * x[i] for i in range(d)]
                    point[0] += 2 * a
                    point.insert(0, -2 * a - a ** 2 - b * (a * x[0] + sum(x) + z))
                    assert max(abs(v) for v in point) <= d + 1
                    value = sum(point) + t * point[1]
                    assert value == t ** 2 - (a - t) ** 2 + b * ((t - a) * x[0] - z)
                    assert value <= t ** 2
                    assert (value == t ** 2) == (a == t and z == 0)
                    inverse = [(point[1] - 2 * a) / b] + [v / b for v in point[2:]]
                    assert inverse == x
                    tests += 1
                    equal += int(value == t ** 2)
    print("tangent identities, exact contacts", tests, equal)


def provisional():
    rng = Random(130273)
    tests = valid = reversals = 0
    # The finite atoms of a partition by all rational endpoints play
    # the role of the cube. False histories die at their assigned time.
    for mode in range(2):
        for _ in range(800):
            domain = set(range(8))
            goal = {x for x in domain if rng.randrange(2)}
            if not goal:
                goal.add(rng.choice(sorted(domain)))
            events = []
            for stage in range(18):
                if rng.randrange(5) == 0:
                    x = rng.choice(sorted(goal if mode else domain))
                    events.append(("point", x, None))
                else:
                    death = rng.choice([None, rng.randint(stage + 1, 28)])
                    allowed = domain - goal if mode and death is None else domain
                    box = {x for x in allowed if rng.randrange(2)}
                    events.append(("box", box, death))
            boxes, requests, accepted = {}, [], set()
            last = set()
            for stage in range(31):
                if stage < len(events):
                    typ, x, death = events[stage]
                    if typ == "point":
                        requests.append((stage, x))
                    elif not any(p in x for _, p in requests):
                        boxes[stage] = x, death
                live = {i: box for i, (box, death) in boxes.items()
                        if death is None or stage < death}
                for j, p in requests:
                    if all(p not in box for i, box in live.items() if i < j):
                        accepted.add(p)
                admitted, remaining = set(), domain.copy()
                for i, box in live.items():
                    if remaining - box:
                        admitted.add(i)
                        remaining -= box
                assert remaining and accepted <= remaining
                reversals += len((last - admitted) & set(live))
                last = admitted
                tests += 1
            if mode:
                answer = domain.copy()
                for typ, box, death in events:
                    if typ == "box" and death is None:
                        answer -= box
                assert remaining == answer and accepted == {x for _, x in requests}
                valid += 1
    assert reversals
    print("provisional stages, valid lists, displaced live boxes", tests, valid, reversals)


if __name__ == "__main__":
    tangent()
    provisional()
