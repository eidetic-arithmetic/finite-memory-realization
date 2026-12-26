"""Exact controls for max-det gauges, recurrent clock cuts, balanced padding and rotating polytopes."""

from fractions import Fraction as F
from itertools import product

import mpmath as mp
import sympy as sp


def whiten_control():
    t = sp.Symbol("t", real=True)
    sigma = sp.Matrix([[sp.Rational(2, 3), sp.Rational(1, 6)],
                       [sp.Rational(1, 6), sp.Rational(1, 3)]])
    direction = sp.Matrix([[1, -1], [-1, -1]])
    line = sigma + t * direction
    assert sp.trace(line) == 1
    assert sigma.det() == sp.Rational(7, 36)
    assert sp.expand(line.det()) == sp.Rational(7, 36) - 2*t*t
    assert sigma * direction != direction * sigma
    whitening = sigma.cholesky().inv()
    assert (whitening * sigma * whitening.T).applyfunc(sp.simplify) == sp.eye(2)
    for vector in (sigma, direction, sigma + sp.Rational(1, 10)*direction):
        assert sp.simplify(sp.trace(whitening * vector * whitening.T) / 2 - sp.trace(vector)) == 0
    assert sp.trace(sigma.inv() * direction) == 0
    print("Noncommuting two-dimensional trace slice: unique max determinant 7/36 and normalized trace gauge")


def congruence(matrix, state, scale=1):
    return scale * matrix * state * matrix.T


def qubit():
    a = sp.Matrix([[-1, -2], [sp.Rational(3, 2), -1]])
    b = a * sp.Matrix([[0, -1], [1, 0]])
    c = sp.trace(a * a.T)
    rho = a * a.T / c
    return a, b, c, rho


def clock_control():
    a, b, c, rho = qubit()
    dim, horizon = 2, 4
    # Blank probability 1/3, nonblank weighted Kraus congruences.
    lazy = ((a, 2/(3*c)), (b, 2/(3*c)), (sp.eye(dim), sp.Rational(1, 3)))
    scales = (sp.eye(2), sp.Matrix([[2, 1], [0, 1]]), sp.Matrix([[1, 0], [2, 3]]),
              sp.Matrix([[1, 1], [2, 3]]), sp.eye(2))
    effects = tuple(s.inv().T * s.inv() for s in scales)

    for date, (left, right) in enumerate(zip(scales, scales[1:])):
        backward = sp.zeros(2)
        for kraus, factor in lazy:
            raw = right * kraus * left.inv()
            backward += factor * raw.T * effects[date + 1] * raw
        assert backward == effects[date]

    physical = {(): rho}
    raw = {(): rho}
    checked = 0
    for date in range(1, horizon + 1):
        next_raw = {}
        next_physical = {}
        for word, previous in physical.items():
            for label, (kraus, factor) in enumerate(lazy):
                extended = (*word, label)
                transformed = scales[date] * kraus * scales[date-1].inv()
                raw_state = congruence(transformed, raw[word], factor)
                physical_state = congruence(kraus, previous, factor)
                recovered = congruence(scales[date].inv(), raw_state)
                assert recovered == physical_state
                assert sp.trace(effects[date] * raw_state) == sp.trace(physical_state)
                next_raw[extended] = raw_state
                next_physical[extended] = physical_state
                checked += 1
        physical, raw = next_physical, next_raw
        if date == 1:
            assert sp.trace(raw[(2,)]) != sp.trace(physical[(2,)])
        if date >= 2:
            vectors = sp.Matrix.hstack(*(sp.Matrix([x[0,0], x[1,1], x[0,1]]) for x in physical.values()))
            assert vectors.rank() == 3
            # These equal-length states recover the fixed shorter columns by summing
            # over preceding letters. Their masses require the backward-effect gauge.
            for label, (kraus, factor) in enumerate(lazy):
                summed = sum((value for word, value in physical.items() if word[-1] == label), sp.zeros(2))
                assert summed == congruence(kraus, rho, factor)
    assert all(sp.trace(raw[word]) == sp.trace(physical[word]) for word in physical)
    print(f"Clock with nonorthogonal date gauges: {checked} exact states, backward effects and cut rank 3")


def normalized_generators():
    a, b, _, _ = qubit()
    basis = (sp.diag(1, 0), sp.diag(0, 1), sp.Matrix([[0, 1], [1, 0]]))
    generators = []
    for k in (a, b):
        columns = []
        for state in basis:
            transformed = congruence(k, state, sp.Rational(1, 4))
            columns.append(sp.Matrix([transformed[0, 0], transformed[1, 1], transformed[0, 1]]))
        generators.append(sp.Matrix.hstack(*columns))
    return tuple(generators)


def evaluate(word, matrices):
    state = sp.eye(matrices[0].rows)
    for letter in word:
        matrix = matrices[abs(letter)-1]
        state = (matrix if letter > 0 else matrix.inv()) * state
    return state


def invert(word):
    return tuple(-letter for letter in reversed(word))


def balance_control():
    generators = normalized_generators()
    inverse_words = ((1, 1), (1, 1, 2, 1, 1))
    for matrix, inverse in zip(generators, inverse_words, strict=True):
        assert evaluate(inverse, generators) == matrix.inv()
    central = (-1, 2)
    boost = (*central, -1, *central, 1)
    conjugate = (-1, *boost, 1)
    targets = ((), central, invert(central), boost, invert(boost), conjugate, invert(conjugate))
    assert all(sum(1 if letter > 0 else -1 for letter in word) == 0 for word in targets)
    assert sum(central) != 0   # Its signed generator-count *vector* is nonzero.
    counts = tuple(max(word.count(-letter) for word in targets) for letter in (1, 2))
    lengths = set()
    for target in targets:
        padding = tuple(letter for i in (1, 2)
                        for _ in range(counts[i-1] - target.count(-i))
                        for letter in (i, -i))
        signed = (*target, *padding)
        assert tuple(signed.count(-i) for i in (1, 2)) == counts
        assert sum(letter > 0 for letter in signed) == sum(counts)
        positive = tuple(out for letter in signed
                         for out in ((letter,) if letter > 0 else inverse_words[-letter-1]))
        lengths.add(len(positive))
        assert evaluate(positive, generators) == evaluate(target, generators)
    assert len(lengths) == 1
    print(f"Balanced padding: {len(targets)} exact quotient actions at common length {lengths.pop()}")


def family(eps=sp.Rational(1, 5)):
    rotation = sp.Matrix([[3, -4], [4, 3]]) / 5
    g = sp.diag(1, rotation)
    reset = sp.diag(1, 0, 0)
    j = sp.Matrix([[1, 0, 0], [1, 0, 0], [0, 0, 0]])
    c = sp.Matrix([[1, eps, 0], [0, 0, 0], [0, 0, 0]])
    residual = (7 * reset - g - j - c) / 4
    return rotation, g, j, c, residual


def triangle():
    eps = sp.Rational(1, 5)
    rotation, g, j, c, residual = family(eps)
    maps = (g, j, c, *(residual for _ in range(4)))
    assert 3/(4-2*eps) < 1
    assert sum(maps, sp.zeros(3)) == sp.diag(7, 0, 0)
    root = sp.sqrt(3)
    vertices = sp.Matrix([[1, 1, 1], [2, -1, -1], [0, root, -root]])
    mass = sp.ones(1, 3)
    stationary = sp.ones(3, 1) / 3
    checked = 0
    for t in range(8):
        incoming = g**t * vertices
        outgoing = g**(t+1) * vertices
        decode = sp.Matrix([[1, outgoing[1,i]/2, outgoing[2,i]/2] for i in range(3)]) / 3
        assert (decode * outgoing).applyfunc(sp.expand) == sp.eye(3)
        converted = [(decode * operator * incoming / 7).applyfunc(sp.expand) for operator in maps]
        assert converted[0] == sp.eye(3) / 7
        assert all(value.is_nonnegative for transfer in converted for value in transfer)
        assert all((outgoing * transfer - operator * incoming / 7).applyfunc(sp.expand) == sp.zeros(3)
                   for transfer, operator in zip(converted, maps, strict=True))
        whole = sum(converted, sp.zeros(3))
        assert mass * whole == mass and whole * stationary == stationary
        checked += len(converted) * 3
    e, tau = sp.eye(3)[:, 0], sp.eye(3)[0, :]
    assert sp.Matrix.hstack(e, j*e, g*j*e).rank() == 3
    assert sp.Matrix.vstack(tau, tau*c, tau*c*g).rank() == 3
    for n in range(13):
        assert (tau*c*g**n*j*e)[0] == 1 + eps*(rotation**n)[0, 0]
    assert 2 * rotation[0, 0] == sp.Rational(6, 5)  # A nonintegral rational is not an algebraic integer.
    print(f"Triangle: {checked} exact letter/vertex/date transitions, rank 3, and 13 cosine readouts")


def choi():
    eps = sp.Rational(1, 5)
    identity = sp.eye(2)
    pauli_x = sp.Matrix([[0, 1], [1, 0]])
    prep = (identity + pauli_x) / 2
    unitary = sp.diag(1, (3 + 4*sp.I) / 5)
    w = sp.Matrix([1, 0, 0, unitary[1, 1]])
    tensor = sp.kronecker_product
    reset = tensor(identity, identity / 2)
    j = tensor(identity, prep)
    c = tensor((identity+eps*pauli_x).T, identity / 2)
    g = w * w.adjoint()
    residual = (7 * reset - c - j - g).applyfunc(sp.simplify)
    lower = tensor(identity, (3-eps/2)*identity-prep)
    assert (7*reset-c-j-lower).eigenvals() == {0: 2, eps: 2}
    lower_test = sp.simplify((w.adjoint()*lower.inv()*w)[0])
    assert lower_test == 1/(2-eps/2) + 1/(3-eps/2) < 1
    assert all(sp.simplify(residual[:i, :i].det()).is_positive for i in range(1, 5))
    # Exact trace preservation after averaging all seven Choi matrices.
    aggregate = (g+j+c+4*(residual/4))/7
    assert (aggregate - reset).applyfunc(sp.simplify) == sp.zeros(4)
    print(f"Rotating qubit: rank-one Choi comparison {lower_test}<1, and strictly positive residual")

    # Simultaneous input/output gauges for the two-sided Choi trace bound.
    selected_y = [sp.diag(1, 0), sp.diag(0, 2), sp.Matrix([[1, 1], [1, 1]]),
                  sp.Matrix([[1, sp.I], [-sp.I, 1]])]
    selected_z = [sp.diag(2, 0), sp.diag(0, 1), sp.Matrix([[1, -1], [-1, 1]]),
                  sp.Matrix([[1, sp.I], [-sp.I, 1]])]
    u = sum(selected_y, sp.zeros(2)).cholesky()
    v = sum(selected_z, sp.zeros(2)).cholesky()
    k = sp.Matrix([[1, 1+sp.I], [-1, 2]])
    altered = v.adjoint() * k * u
    old = [sp.simplify(sp.trace(z*k*y*k.adjoint())) for y, z in product(selected_y, selected_z)]
    u_inv, v_inv = u.inv(), v.inv()
    normalized_y = [(u_inv * y * u_inv.adjoint()).applyfunc(sp.simplify) for y in selected_y]
    normalized_z = [(v_inv * z * v_inv.adjoint()).applyfunc(sp.simplify) for z in selected_z]
    new = [sp.simplify(sp.trace(z * altered * y * altered.adjoint()))
           for y, z in product(normalized_y, normalized_z)]
    assert new == old
    total = sp.simplify(sp.trace(altered*altered.adjoint()))
    assert total == sum(old) <= 16 * max(old)
    print(f"Two-sided Choi gauge: trace {total}, exact sum of 16 basis readings, upper bound {16*max(old)}")


ROOTS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def pair_mul(left, right):
    a, b = left
    c, d = right
    return a*c-b*d, a*d+b*c


def product_root(indices):
    root = ROOTS[0]
    for index in indices:
        root = pair_mul(root, ROOTS[index])
    return root


def fourier():
    eps = F(1, 5)
    for k in (3, 5, 7):
        total, real, imaginary = 0, 0, 0
        for labels in product(range(4), repeat=k):
            a, b = product_root(labels)
            weight = 1 + eps*a
            total += weight
            real += a*weight
            imaginary += b*weight
        assert total == 4**k and real/total == eps/2 and imaginary == 0

    for root in ROOTS:
        realization = tuple(F(1 + pair_mul(root, z)[0], 4) for z in ROOTS)
        assert all(value >= 0 for value in realization) and sum(realization) == 1
        moment = tuple(sum(weight*z[i] for weight, z in zip(realization, ROOTS, strict=True))
                       for i in (0, 1))
        assert pair_mul(root, moment) == (F(1, 2), F(0))
        frequent = (root[0], -root[1])
        assert sum(weight*((point[0]-frequent[0])**2 + (point[1]-frequent[1])**2)
                   for weight, point in zip(realization, ROOTS, strict=True)) == 1
    print("Fourier: exact normalized moment eps/2 on 4-grids at 3, 5, 7 blocks; product-mixture moment and chord checks")


def convergents(entries):
    p0, q0, p1, q1 = 0, 1, 1, 0
    for digit in entries:
        p0, q0, p1, q1 = p1, q1, digit*p1+p0, digit*q1+q0
        yield p1, q1


def polygon_and_waits():
    mp.mp.dps = 75
    # In a cardinal square the 3/5, 4/5 rotation has exact
    # nearest-side support factor |cos theta|+|sin theta|.
    square_support = sp.Rational(3, 5) + sp.Rational(4, 5)
    assert square_support == sp.Rational(7, 5)
    for k in (2, 20, 100, 1000, 10**6):
        d = int(mp.ceil(4*mp.sqrt(k)))
        assert (k-1)*(-mp.log(mp.cos(mp.pi/d))) < mp.log(2)

    count = 0
    for entries in ([0] + [1]*11, [0, 2, 3, 5, 30, 1, 60, 2]):
        angle = (1+mp.sqrt(5))/2  # exact continued fraction tail used numerically
        for digit in reversed(entries):
            angle = digit+1/angle
        fractions = tuple(convergents(entries))
        for (p, q), (_, next_q) in zip(fractions, fractions[1:]):
            if q < 3:
                continue
            assert abs(q*angle-p) < 1/mp.mpf(next_q)
            assert (q-1) * abs(angle - mp.mpf(p)/q) <= 1/mp.mpf(q)
            phases = [mp.exp(2j*mp.pi*harmonic*angle) for harmonic in (1, 2)]
            averages = [(1-phase**q)/(q*(1-phase)) for phase in phases]
            assert all(abs(value) <= 2*mp.pi*harmonic/q
                       for harmonic, value in enumerate(averages, start=1))
            d = 100*q
            nearest = abs(d*angle - mp.nint(d*angle))
            z = mp.pi/d
            shift = 2*z*nearest
            log_growth = mp.log(mp.cos(z-shift)/mp.cos(z))
            assert log_growth <= 4*mp.pi**2*nearest/d**2
            for n in (q**3, q**2*next_q):
                assert n*log_growth-mp.log(mp.cos(z)) < mp.log(2)
            assert q**3//(q+1) == q*q-q
            count += 1
    print(f"Polygon arithmetic: exact square support 7/5 and high-precision checks on {count} convergent pairs")


if __name__ == "__main__":
    whiten_control()
    clock_control()
    balance_control()
    triangle()
    choi()
    fourier()
    polygon_and_waits()
