"""Exact deterministic one-use table of Theorem 10.1, using sparse binary words.

No compiler, external verifier, oracle, random choice, state or network access.
A binary word of length n is the finite set of indices in [0,n) at which it is
one. Selection reindexes those indices into the packed list seen at the output.
All indices and all alphabet bounds are Python integers, including slot lengths.
"""

from dataclasses import dataclass

from rule import COLOURS, DENOMINATOR, FIXED, LENGTH, NAMES, READS, numerator

D = len(NAMES)
R = DENOMINATOR
L = len(FIXED)
COLOUR_COUNT = len(COLOURS)
KEY = (2 * L + 1) * COLOUR_COUNT
RADIX = 2 * KEY
# A path in rule.py is written in the order of application. A prefix in the
# composition convention of Section 2 is thus a suffix of this tuple.
PREFIX = tuple(sorted({w[k:] for w in READS + FIXED for k in range(len(w) + 1)},
                      key=lambda w: (len(w), w)))
EXT = {i: tuple(w for w in PREFIX if w and abs(w[0]) == i) for i in NAMES}
FIRST = {}
TABLES = 0
for name in NAMES:
    FIRST[name] = TABLES + 1
    TABLES += RADIX ** len(EXT[name])
HEIGHT = 12 * TABLES + 1
P = 2 * HEIGHT
PUBLIC_SIZE = 2 * KEY * 8 ** (2 * D)  # size of G alone
GROUPS = (8,) * (2 * D) + (2,) * (len(PREFIX) - 1) + (KEY,) * len(PREFIX)
K = len(GROUPS)
Q_MIN = 1000 * (1 + P + D + K + R + PUBLIC_SIZE + L + LENGTH)
LOG_Q = (Q_MIN - 1).bit_length()
Q = 1 << LOG_Q
SLOT_BITS = Q ** 70
M = Q ** 130
CYCLIC = M * (M + 1)
ARRAY_BITS = 2 * P * D * SLOT_BITS
PACKED_BITS = P * D * SLOT_BITS
AUDIT_BITS = sum(GROUPS)
BINARY_PAD_BITS = PACKED_BITS + K + L + 1

Bits = frozenset[int]
Audit = frozenset[tuple[int, int]]  # (group number, index within group)


@dataclass(frozen=True, slots=True)
class Public:
    left: tuple[int, ...]
    right: tuple[int, ...]
    identifier: int
    key: int
    copy: int


@dataclass(frozen=True, slots=True)
class Projection:
    x: Bits
    u: Audit
    # W is in (copy, coordinate, size) order, small size first.
    w: tuple[int, ...]
    e: int


@dataclass(frozen=True, slots=True)
class First:
    visible: Projection
    y: Bits
    v: Audit
    declaration: int


@dataclass(frozen=True, slots=True)
class Packet:
    primary: Bits
    audit: int
    declaration: int
    flag: int
    bonus: tuple[int, ...]


@dataclass(frozen=True, slots=True)
class Second:
    public: Public
    hidden: tuple[int, ...]
    pad: Packet


@dataclass(frozen=True, slots=True)
class Observation:
    public: Public
    audit: int
    primary: Bits
    encrypted: Packet


def require(valid):
    if not valid:
        raise ValueError("letter outside the specified alphabet")


def below(x, n):
    return isinstance(x, int) and 0 <= x < n


def digit_tuple(x, bounds):
    return isinstance(x, tuple) and len(x) == len(bounds) and all(
        below(t, b) for t, b in zip(x, bounds))


def check_bits(word, length):
    require(isinstance(word, frozenset) and all(below(i, length) for i in word))


def check_audit(word):
    require(isinstance(word, frozenset) and all(
        below(i, K) and below(j, GROUPS[i]) for i, j in word))


def check_inputs(a, b):
    check_bits(a.visible.x, ARRAY_BITS)
    check_bits(a.y, ARRAY_BITS)
    check_audit(a.visible.u)
    check_audit(a.v)
    require(digit_tuple(a.visible.w, (M, M + 1) * (2 * R)))
    require(below(a.visible.e, 2) and below(a.declaration, 1 << L))
    p = b.public
    require(digit_tuple(p.left, (8,) * D) and digit_tuple(p.right, (8,) * D))
    require(below(p.identifier, 2) and below(p.key, KEY) and below(p.copy, 2))
    require(digit_tuple(b.hidden, GROUPS))
    check_bits(b.pad.primary, PACKED_BITS)
    require(below(b.pad.audit, 1 << K) and below(b.pad.declaration, 1 << L))
    require(below(b.pad.flag, 2) and digit_tuple(b.pad.bonus, (CYCLIC,) * R))


def public_indices(g):
    return (g.left + g.right + (g.identifier,) * (len(PREFIX) - 1)
            + (g.key,) * len(PREFIX))


def unpack(g, hidden):
    keys = hidden[-len(PREFIX):]
    ids = (g.identifier,) + hidden[2 * D:-len(PREFIX)]
    return {w: bit * KEY + (key - g.key) % KEY
            for w, bit, key in zip(PREFIX, ids, keys)}


def claims(record):
    bits = {w: record[w] == record[()] for w in FIXED}
    colours = {w: COLOURS[record[w] % COLOUR_COUNT] for w in READS}
    bitmap = sum(int(bits[w]) << i for i, w in enumerate(FIXED))
    return bitmap, numerator(colours, bits)


def label(record, name, row):
    value = 0
    for w in EXT[name]:
        target = w if (w[0] > 0) == row else w[1:]
        value = RADIX * value + record[target]
    return FIRST[name] + value


def widths(digit, u):
    """Lengths of the four initial segments of the chains in one index."""
    b, c, z = digit >> 2, (digit >> 1) & 1, digit & 1
    t = 4 * (u - 1) + 2 * c + z + 1
    first = (t, b * HEIGHT) if c else (b * HEIGHT, t)
    second = (HEIGHT - t, (1 - b) * HEIGHT) if z else ((1 - b) * HEIGHT, HEIGHT - t)
    return first + second


def selections(g, hidden, record, row):
    digits = g.left + g.right if row else hidden[:2 * D]
    return tuple(widths(digits[i] ^ digits[D + i], label(record, name, row))
                 for i, name in enumerate(NAMES))


def select(raw, masks):
    """Select set bits inside a prefix and give them their exact packed ranks."""
    result = set()
    for raw_bit in raw:
        slot, bit = raw_bit >> (70 * LOG_Q), raw_bit & (SLOT_BITS - 1)
        i, position = divmod(slot, 2 * P)
        chain, depth = divmod(position, HEIGHT)
        parts = masks[i]
        if depth < parts[chain]:
            rank = i * P + sum(parts[:chain]) + depth
            result.add(rank * SLOT_BITS + bit)
    return frozenset(result)


def audit_at(raw, indices):
    return sum(1 << group for group, index in enumerate(indices) if (group, index) in raw)


def evaluate(a: First, b: Second) -> tuple[Projection, Observation]:
    """Output pair for a single use. The public input includes H as its copy bit."""
    check_inputs(a, b)
    g, hidden, pad = b.public, b.hidden, b.pad
    record = unpack(g, hidden)
    bitmap, j = claims(record)
    rows = selections(g, hidden, record, True)
    columns = selections(g, hidden, record, False)
    bonus = []
    for i in range(R):
        big = int(i >= j)
        noise = a.visible.w[2 * (g.copy * R + i) + big]
        # Subgroup step is the complementary factor of M*(M+1).
        bonus.append((pad.bonus[i] + (M + 1 - big) * noise) % CYCLIC)
    protected = Packet(
        pad.primary ^ select(a.visible.x, rows),
        pad.audit ^ audit_at(a.visible.u, hidden),
        pad.declaration ^ a.declaration,
        pad.flag ^ (a.visible.e if a.declaration != bitmap else 0),
        tuple(bonus))
    return a.visible, Observation(g, audit_at(a.v, public_indices(g)),
                                  select(a.y, columns), protected)


def describe():
    print("Generator count", D, "colours", COLOUR_COUNT)
    print("Queries", len(READS), "colours,", L, "fixed points,", LENGTH, "steps")
    print("Prefixes", len(PREFIX), "extensions", tuple(len(EXT[i]) for i in NAMES))
    print("Audit groups", K, "bits per audit array", AUDIT_BITS)
    print("Chain height h =", HEIGHT)
    print(f"Q = 2^{LOG_Q}, bits per slot = 2^{70 * LOG_Q}, M = 2^{130 * LOG_Q}")
    print("Bits per primary array = 2*p*d*ell, with p = 2*h")
    print("Bit length of that integer", ARRAY_BITS.bit_length())


if __name__ == "__main__":
    describe()
