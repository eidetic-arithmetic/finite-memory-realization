"""Exact checks for the shared prefix, payment and signed support identities."""

from fractions import Fraction as Q
from itertools import product


def dot(left, right):
    return sum((x * y for x, y in zip(left, right, strict=True)), Q(0))


def lift(point):
    scale = Q(1, 4 * len(point))
    return tuple(Q(1, 4) + scale * x for x in point) + (Q(3, 4) - scale * sum(point),)


def corners(box):
    return tuple(product(*box))


def support(points, direction):
    return max(dot(point, direction) for point in points)


def nonterminating_digits(value, base, count):
    digits = []
    for _ in range(count):
        value *= base
        digit = (value.numerator - 1) // value.denominator
        digits.append(digit)
        value -= digit
        assert 0 < value <= 1
    return digits


def prefix(digits, base):
    return sum((Q(digit, base ** (j + 1)) for j, digit in enumerate(digits)), Q(0))


def interleaved_prefix(tracks, width):
    bits = []
    for digits in zip(*tracks, strict=True):
        for bit_index in reversed(range(width)):
            bits.extend((digit >> bit_index) & 1 for digit in digits)
    return tuple(prefix(bits[i::len(tracks)], 2) for i in range(len(tracks)))


def box_pass(box, proposed_prefix, *, strict):
    scale = Q(1, 4 * len(box))
    cuts = tuple((coordinate - Q(1, 4)) / scale for coordinate in proposed_prefix[:-1])
    sum_cut = (Q(3, 4) - proposed_prefix[-1]) / scale
    least = tuple(max(low, cut) for (low, _), cut in zip(box, cuts, strict=True))
    if strict:
        return (all(cut < high for (_, high), cut in zip(box, cuts, strict=True))
                and sum(least) < sum_cut)
    return (all(value <= high for (_, high), value in zip(box, least, strict=True))
            and sum(least) <= sum_cut)


def check_joint_prefixes():
    inner = ((Q(1, 4), Q(3, 4)), (Q(0), Q(1, 2)))
    outer = ((Q(0), Q(1)), (Q(0), Q(1)))
    count = 0
    for box in (inner, outer):
        for point in corners(box) + (tuple((low + high) / 2 for low, high in box),):
            lifted = lift(point)
            assert sum(lifted) == Q(5, 4)
            for base in (2, 4, 8, 16):
                tracks = [nonterminating_digits(value, base, 12) for value in lifted]
                for n in range(1, 13):
                    joint = tuple(prefix(track[:n], base) for track in tracks)
                    assert interleaved_prefix([track[:n] for track in tracks], base.bit_length() - 1) == joint
                    assert all(0 < val - x <= Q(1, base ** n)
                               for x, val in zip(joint, lifted, strict=True))
                    assert box_pass(box, joint, strict=True)
                    assert box_pass(outer, joint, strict=False)
                    count += 1
    for addressed in product(tuple(Q(j, 16) for j in range(17)), repeat=3):
        if box_pass(inner, addressed, strict=True):
            assert box_pass(outer, addressed, strict=False)
    # A weakly passing, hence non-failing, endpoint need not pass strictly.
    endpoint = lift((Q(3, 4), Q(1, 2)))
    assert box_pass(inner, endpoint, strict=False)
    assert not box_pass(inner, endpoint, strict=True)
    return count


def simplex_grid(dimension, divisor):
    for numerators in product(range(divisor + 1), repeat=dimension):
        if sum(numerators) == divisor:
            yield tuple(Q(j, divisor) for j in numerators)


def clip(number):
    return min(Q(1), max(Q(0), number))


def check_available():
    count = 0
    base = 4
    for price in simplex_grid(3, 5):
        for digits in product(range(base), repeat=3):
            digit = dot(price, digits)
            for j in range(-20, 35):
                available = Q(j, 13)
                new_unclipped = base * available - digit
                slack = base * clip(available) - digit - clip(new_unclipped)
                assert abs(slack) <= base
                if new_unclipped >= 0:
                    assert 0 <= slack <= base
                    assert slack ** 2 <= base * slack
                count += 1
    return count


def check_discount_and_flux():
    base, links, anchor_count = 32, 4, 20
    discount = Q(links, base)
    points = (lift((Q(1, 3), Q(4, 5))), lift((Q(1, 2), Q(0))))
    count = 0
    for point in points:
        for length in range(1, 10):
            # Deliberately different from the geometric tracial weights.
            masses = tuple(Q(j + 1, (j + 3) ** 2) for j in range(length + 1))
            tracks = [nonterminating_digits(coordinate, base, length) for coordinate in point]
            for price in simplex_grid(3, 4):
                digits = [dot(price, digit) for digit in zip(*tracks, strict=True)]
                h = [sum((Q(digits[j], base ** (j + 1 - i))
                          for j in range(i, length)), Q(0)) for i in range(length + 1)]
                value = dot(point, price)
                w = [clip(base ** i * (value - prefix(digits[:i], base)))
                     for i in range(length + 1)]
                assert all(item ** 2 <= base * item for item in (
                    base * w[i] - digits[i] - w[i + 1] for i in range(length)
                ))
                slack = sum(discount ** i * masses[i] * (base * w[i] - digits[i] - w[i + 1])
                            for i in range(length))
                linked_flux = sum(discount ** i * (masses[i] - links * masses[i + 1])
                                  * (h[i + 1] - w[i + 1]) for i in range(length))
                boundary = discount ** length * masses[-1] * (h[-1] - w[-1])
                assert masses[0] * (h[0] - w[0]) == (-slack + linked_flux) / base + boundary
                # The scalar root flux cancels its nontracial mass drift.
                root_flux = (1 - anchor_count * masses[0]) * h[0]
                assert anchor_count * masses[0] * h[0] + root_flux == h[0]
                count += 1
    return count


def signed_grid(dimension, divisor):
    for coordinates in product(range(-divisor, divisor + 1), repeat=dimension):
        if sum(map(abs, coordinates)) == divisor:
            yield tuple(Q(x, divisor) for x in coordinates)


def check_signed():
    regions = (
        ((Q(1, 4), Q(3, 4)), (Q(0), Q(1, 2))),
        ((Q(0), Q(1)), (Q(1, 3), Q(2, 3)), (Q(1, 2), Q(7, 8))),
    )
    count = 0
    for box in regions:
        vertices = corners(box)
        lifted = tuple(lift(x) for x in vertices)
        dimension = len(box)
        scale = Q(1, 4 * dimension)
        constant = Q(dimension + 3, 4)
        for point in vertices:
            for deficit in product((Q(0), Q(1, 13)), repeat=dimension + 1):
                score = tuple(x - error for x, error in zip(lift(point), deficit, strict=True))
                cost = (constant - sum(score)) / scale
                reward = tuple((x - Q(1, 4)) / scale for x in score[:-1])
                assert cost >= 0
                for direction in signed_grid(dimension, 4):
                    offset = max(Q(0), -min(direction))
                    price = tuple(x + offset for x in direction) + (offset,)
                    bound = support(vertices, direction)
                    assert support(lifted, price) == sum(direction) / 4 + scale * bound + offset * constant
                    assert dot(score, price) <= support(lifted, price)
                    assert dot(reward, direction) <= bound + offset * cost <= bound + cost
                    count += 1
        # The unit cost coefficient is attained for a negative coordinate price.
        point = vertices[0]
        direction = (-1,) + (0,) * (dimension - 1)
        cost = Q(1, 7) / scale
        reward = (point[0] - cost,) + point[1:]
        assert dot(reward, direction) == support(vertices, direction) + cost
    return count


if __name__ == "__main__":
    print(f"Checked {check_joint_prefixes()} endpoint prefixes, {check_available()} slacks, "
          f"{check_discount_and_flux()} telescopes, and {check_signed()} signed supports.")
