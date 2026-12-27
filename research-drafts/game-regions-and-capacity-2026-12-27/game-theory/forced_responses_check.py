"""Exact checks of the graph construction and the recognition bounds."""

from fractions import Fraction as Q
from itertools import product


def graph_scores():
    count = 0
    xs = [Q(i, 6) for i in range(7)]
    a = Q(3, 7)
    for x, u, v in product(xs, repeat=3):
        distance = abs(u-v)
        for n in range(1, 10):
            slack = distance + Q(3, 2**(n+1))
            a_n = a - slack
            assert distance + Q(1, 2**n) < a-a_n < distance + Q(2, 2**n)
            t = u*u-a_n
            assert t >= u*u-a+distance
            assert x*x+a-(2*x*u-t) == (x-u)**2 + slack > 0
            count += 1
    return count


def recognition_bounds():
    count = 0
    for sizes in ([0]*8, [0, 0, 3, 9, 14, 81, 82, 82], list(range(8))):
        points = [(Q(0), Q(0)), (Q(1), Q(0)), (Q(1), Q(1))]
        for i, limit in enumerate(sizes, 1):
            for guess in sorted({0, limit//2, limit}):
                points.append((Q(1, 2**guess), Q(3, 2**(i+1))))
        for n, limit in enumerate(sizes, 1):
            threshold = Q(1, 2**n)
            chosen = (Q(1, 2**limit), Q(3, 2**(n+1)))
            assert chosen in points and chosen[1] > threshold
            if limit:
                assert chosen[0] < Q(1, 2**(limit-1))
            budget = Q(1, 2**(limit+n+2))
            for t, v in points:
                assert v <= 2**limit*t + Q(3, 4)*threshold
            # At fixed regret a linear-programming extremizer lies on a segment.
            for (t, v), (s, w) in product(points, repeat=2):
                if t <= budget < s:
                    alpha = (budget-t)/(s-t)
                    assert (1-alpha)*v+alpha*w <= threshold
                    count += 1
    return count


if __name__ == "__main__":
    print(f"Checked {graph_scores()} lifted regrets and "
          f"{recognition_bounds()} extremal recognition mixtures.")
