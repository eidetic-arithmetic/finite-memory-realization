"""Exact finite algebra checks supporting quadratic-prefix.tex."""

from fractions import Fraction as Q
from itertools import product
from random import Random


# Real 2 by 2 matrices stored in row-major order.
IDENTITY = (Q(1), Q(0), Q(0), Q(1))
ZERO = (Q(0),) * 4


def scale(c, m):
    return tuple(c * entry for entry in m)


def add(*ms):
    return tuple(sum(xs, Q(0)) for xs in zip(*ms, strict=True))


def sub(m, n):
    return add(m, scale(-1, n))


def mul(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def jordan(m, n):
    return scale(Q(1, 2), add(mul(m, n), mul(n, m)))


def commutator(m, n):
    return sub(mul(m, n), mul(n, m))


def trace(m):
    return m[0] + m[3]


def sample_matrix(rng):
    a, b, c = (Q(rng.randint(-5, 5), 7) for _ in range(3))
    return a, b, b, c


def check_change_of_weight():
    rng = Random(751)
    count = 0
    for _ in range(36):
        z, a, y = (sample_matrix(rng) for _ in range(3))
        s = mul(z, z)

        def value(t):
            v = add(IDENTITY, scale(t, a))
            st = mul(v, mul(s, v))
            return trace(mul(mul(st, st), y))

        # Extract the linear coefficient of the quartic at 0,1,2,3,4.
        derivative = sum(c * value(i) for i, c in enumerate((-25, 48, -36, 16, -3))) / 12
        correction = trace(mul(commutator(s, a), commutator(s, y)))
        assert derivative == 4 * trace(mul(mul(s, s), jordan(a, y))) + correction
        count += 1
    return count


def check_witness_score():
    # Substitute the rank and backward identities on each individual level.
    # The action of a link on the next-level data is represented by the
    # matrices next_f and next_h, so their clock factor is one level later.
    rng = Random(1027)
    count = 0
    for a, n in product((8, 16, 32), range(7)):
        m, ell = 4, 30
        discount = Q(m, a)
        k = discount ** n
        f, h, next_f, next_h = (sample_matrix(rng) for _ in range(4))
        digit = sub(scale(a, h), next_h)
        rank_difference = scale(k, sub(sub(scale(a, f), digit), next_f))
        nonroot = sub(f, h) if n else ZERO
        link_difference = sub(scale(discount * k, sub(next_f, next_h)),
                              scale(m * k, nonroot))
        correction = add(scale(-Q(ell, a), rank_difference),
                         scale(-Q(ell, m), link_difference))
        root_difference = ZERO if n else scale(ell, sub(f, h))
        assert add(correction, root_difference) == ZERO
        count += 1
    return count


def check_clipped_prefixes():
    # p(x,y) = x^2 - y and z=(s,s^2). Allow the closed tolerance in
    # the upper test including the endpoints of the ambient box.
    passing = failing = clipped = 0
    for a, n in ((2, 3), (4, 1), (8, 0)):
        b = Q(1, a ** (n + 1))
        for i, j in product(range(a ** (n + 1)), repeat=2):
            x, y = (i - i % a) * b, (j - j % a) * b
            dx, dy = i % a, j % a
            next_x, next_y = i * b, j * b
            old = a ** n * (x * x - y)
            new = a ** (n + 1) * (next_x * next_x - next_y)
            c0 = min(10, max(-10, old))
            c1 = min(10, max(-10, new))
            residual = a * c0 - c1 + 2 * x * dx - dy + b * dx ** 2
            lo = max(next_y, next_x ** 2)
            hi = min(next_y + 2 * b, min(1, next_x + 2 * b) ** 2)
            if lo <= hi:
                assert (c0, c1) == (old, new) and residual == 0
                passing += 1
            else:
                assert abs(residual) <= 10 * (a + 1) + 4 * a
                failing += 1
            clipped += (c0, c1) != (old, new)
    assert passing and failing and clipped
    return passing, failing, clipped


def vec_add(*vs):
    return tuple(add(*ms) for ms in zip(*vs, strict=True))


def vec_scale(c, v):
    return tuple(scale(c, m) for m in v)


def quad(v):
    x, y = v
    return add(scale(2, mul(x, x)), scale(3, jordan(x, y)), scale(-5, mul(y, y)))


def gradient(v):
    # p = Q + 7x - 11y + const.
    x, y = v
    return (add(scale(4, x), scale(3, y), scale(7, IDENTITY)),
            add(scale(3, x), scale(-10, y), scale(-11, IDENTITY)))


def dot(v, w):
    return add(*(jordan(m, n) for m, n in zip(v, w, strict=True)))


def check_matrix_recursion():
    rng = Random(20261227)
    count = 0
    for a, n in product((4, 8, 32), range(10)):
        x, d, h, w = (tuple(sample_matrix(rng) for _ in range(2)) for _ in range(4))
        b = Q(1, a ** (n + 1))
        v = vec_add(x, vec_scale(a * b, h))
        rho = vec_add(vec_scale(a, h), vec_scale(-1, d), vec_scale(-1, w))
        next_x = vec_add(x, vec_scale(b, d))
        prefix = add(scale(-1, dot(gradient(x), d)), scale(-b, quad(d)))
        old = add(scale(a, dot(gradient(x), h)), scale(a * a * b, quad(h)))
        new = add(dot(gradient(next_x), w), scale(b, quad(w)))
        assert sub(add(prefix, old), new) == sub(dot(gradient(v), rho), scale(b, quad(rho)))
        count += 1
    return count


if __name__ == "__main__":
    print("Weight derivatives", check_change_of_weight())
    print("Witness operator cancellations", check_witness_score())
    print("Passing, failing, clipped prefixes", check_clipped_prefixes())
    print("Polarized matrix recursions", check_matrix_recursion())
