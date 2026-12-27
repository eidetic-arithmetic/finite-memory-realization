"""Eleven-permutation score of Section 10. Paths here are in walking order."""

from itertools import permutations, product
from typing import NamedTuple

G, X, Y, P = 1, 2, 3, 4
DATA = (X, Y)
LETTERS = (X, -X, Y, -Y)
TREE = (5, 6, 7, 8)
PAY = (9, 10)
SPACE = 11
NAMES = tuple(range(1, SPACE + 1))
DENOMINATOR = 7
IDLE, PRIMARY, PAYMENT = range(3)


class Mark(NamedTuple):
    kind: int
    head: int
    digit: int = 0
    beta: int = 0
    j0: int = 0
    j1: int = 1
    parser: int = 1
    term: int = 1
    answer: int = 0
    initial: int = 0
    label: int = 0


def palette():
    yield Mark(IDLE, 1)
    for h, d, b in product(range(2), repeat=3):
        for j0, j1 in permutations(range(4), 2):
            for c, t, r in product(range(1, 8), range(2), range(2)):
                yield Mark(PRIMARY, h, d, b, j0, j1, c, t, r)
    for h, a, j in product(range(2), repeat=3):
        yield Mark(PAYMENT, h, initial=a, label=j)


COLOURS = tuple(palette())
INDEX = {m: i for i, m in enumerate(COLOURS)}


def inverse(path):
    return tuple(-letter for letter in reversed(path))


def colour_paths():
    yield ()
    yield (G,)
    yield (G, G)
    for name in DATA + TREE + tuple(-a for a in TREE):
        yield (name,)
        yield (name, G)
    for name in PAY:
        for length in range(3):
            yield (name,) + (G,) * length
    for length in range(1, 12):
        yield (SPACE,) * length
        yield (SPACE,) * length + (G,)


def pairs():
    yield (P,), ()
    yield (G, P), (G,)
    yield (G, P), (P, G)
    for name in LETTERS:
        yield (G, P), (P, G, name)
    for name in DATA + TREE + PAY:
        yield (G, name), (name, G)


READS = tuple(colour_paths())
PAIRS = tuple(pairs())
FIXED = tuple(a + inverse(b) for a, b in PAIRS)
LENGTH = sum(map(len, READS + FIXED))
assert (len(COLOURS), len(READS), len(FIXED), LENGTH) == (2697, 51, 15, 248)
assert len(set(PAIRS)) == len(set(FIXED)) == len(FIXED)


def _checks(colour, eq):
    """Yield the local obligations. The caller takes their conjunction."""
    x = colour[()]
    nxt = colour[G,]
    last = bool(nxt.head)

    def end(name):
        return bool(colour[name, G].head)

    if not last:
        yield nxt.kind == x.kind
    if x.kind == PRIMARY:
        if x.head:
            yield (x.parser, x.term, x.answer) == (1, 1, 0)
            yield eq[(P,), ()]
        elif last:
            yield x.beta == x.digit
        for name in DATA:
            y = colour[name,]
            yield (y.kind, y.head, end(name)) == (PRIMARY, x.head, last)
            if not x.head:
                yield x.digit == y.digit
            if not last:
                yield eq[(G, name), (name, G)]
        if not last:
            yield x.beta == nxt.beta
            z = 2 * x.parser + nxt.digit
            command = z - 8
            yield nxt.parser == (z if z < 8 else 1)
            term, answer = x.term, x.answer
            if command == 5 or command == 6:
                term &= int(eq[(P,), ()] == (command == 5))
            elif command == 7:
                term, answer = 1, term | answer
            yield (nxt.term, nxt.answer) == (term, answer)
            if command == 0:
                target = (G,)
            elif 1 <= command <= 4:
                target = (P, G, LETTERS[command - 1])
            else:
                target = (P, G)
            yield eq[(G, P), target]
            for j, name in enumerate(TREE):
                y = colour[name,]
                yield (y.kind, y.head) == (PRIMARY, x.head)
                if x.head:
                    yield (y.j0, y.j1)[x.beta] == j
                else:
                    yield x.digit == y.digit
                yield end(name) == end(G)
                if not end(name):
                    yield eq[(G, name), (name, G)]
        if x.head:
            for bit, j in enumerate((x.j0, x.j1)):
                name = -TREE[j]
                y = colour[name,]
                yield (y.kind, y.head, end(name), y.beta) == (PRIMARY, 1, False, bit)
            if last:
                for k in range(1, 12):
                    path = (SPACE,) * k
                    y = colour[path]
                    yield not (y.kind == PRIMARY and y.head and colour[path + (G,)].head)
    if x.kind == PAYMENT:
        if not last:
            yield x.initial == nxt.initial
        for j, name in enumerate(PAY[:1] if x.initial else PAY):
            y = colour[name,]
            yield x.head == y.head
            if x.initial:
                yield y.kind == PRIMARY and end(name) == last
                if last:
                    yield y.answer == 1
            else:
                yield y.kind == PAYMENT and not end(name)
                yield colour[name, G, G].head == last
                if x.head:
                    yield y.label == j
            if not last:
                yield eq[(G, name), (name, G)]


def payment_and_error(colours, fixed):
    """Input dictionaries indexed by READS and FIXED, with Mark and bit values."""
    x = colours[()]
    z = int(x.kind == PAYMENT and x.head and colours[G,].head)
    eq = {pair: bool(fixed[path]) for pair, path in zip(PAIRS, FIXED)}
    return z, int(not all(_checks(colours, eq)))


def numerator(colours, fixed):
    z, bad = payment_and_error(colours, fixed)
    return 6 + z - 6 * bad
