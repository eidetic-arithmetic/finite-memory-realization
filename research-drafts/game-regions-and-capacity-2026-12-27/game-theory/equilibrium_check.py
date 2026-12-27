"""Exact rational instances of the equilibrium constructions."""

from fractions import Fraction as Q
from itertools import product


def check_local():
    # A union of a triangle, an isolated point and a line segment.
    origin = (Q(1, 4), Q(1, 4))
    groups = ((0, 1, 2), (3, 4, 5, 6), (7, 8, 9))
    checked = boundary = 0
    for x, y in product((Q(k, 24) for k in range(25)), repeat=2):
        forms = (x, y, Q(1, 2)-x-y, x-Q(3, 4), Q(3, 4)-x, y-Q(1, 3),
                 Q(1, 3)-y, x+y-Q(5, 4), Q(5, 4)-x-y, x-Q(1, 2),
                 x-origin[0], y-origin[1])
        desired = (x+y <= Q(1, 2) or (x, y) == (Q(3, 4), Q(1, 3))
                   or x+y == Q(5, 4) and x >= Q(1, 2))
        # Enumerate the whole maximizing face, including ties at zero forms.
        choices = [(1,) if z > 0 else (-1,) if z < 0 else (1, -1) for z in forms]
        zero_copy = False
        for signs in product(*choices):
            assert sum(s*l for s, l in zip(signs, forms)) == sum(map(abs, forms))
            zero_copy |= any(all(signs[j] > 0 for j in group) for group in groups)
            gain = sum(-signs[-2+i]*(origin[i]-u) for i, u in enumerate((x, y)))
            assert gain == abs(x-origin[0]) + abs(y-origin[1])
            assert desired or gain > 0
        assert desired == zero_copy
        boundary += int(0 in forms)
        checked += 1
    assert boundary > 0
    return checked, boundary


def check_copy():
    grid = [Q(i, 8) for i in range(9)]
    count = 0
    for x, y, z in product(grid, grid, (-1, Q(-1, 2), 0, Q(1, 2), 1)):
        first = y*z == max(0, z)
        second = z*(x-y) == abs(x-y)
        if first and second:
            assert y == x
        if y == x and z == 0:
            assert first and second
        count += 1
    return count


def check_comparison():
    # r is the probability of issuing a comparison. h is the score maximum.
    grid = [Q(i, 6) for i in range(7)]
    count = 0
    for h, score, d, r in product(grid, repeat=4):
        if score > h:
            continue
        compare = r*(h-score-d) == max(0, h-score-d)
        targeted = r*score == r*h
        if compare and targeted:
            assert score >= h-d
        if score >= h-d and r == 0:
            assert compare and targeted
        count += 1
    return count


def check_detector():
    grid = [Q(i, 6) for i in range(7)]
    count = 0
    for x, d, a, b, r in product(grid, repeat=5):
        # Test the expansion into one variable from each physical copy.
        score = r*r-a*a-b*b+2*a*x+2*b*d-x*x-d*d
        assert score == r*r - (x-a)**2 - (d-b)**2
        if score > 0 and d > 0:
            assert -d < -d/2
        count += 1
    return count


if __name__ == "__main__":
    full, tied = check_local()
    print(f"Checked {full} local profiles ({tied} with ties), "
          f"{check_copy()} copy profiles, {check_comparison()} comparison profiles "
          f"and {check_detector()} open-ball tests.")
