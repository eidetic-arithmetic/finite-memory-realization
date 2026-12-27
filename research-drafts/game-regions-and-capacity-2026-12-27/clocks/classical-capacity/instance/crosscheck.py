"""Second implementation in composition order for Theorem 10.1.

This checks the written paths and constants independently of their generators
in rule.py. It also tests inconsistent comparison answers and all scores, and
selects bits at both sides of every relevant chain boundary.
"""

from itertools import product
from random import Random

import network as net
import rule as r

x1 = 2
x2 = 3
pp = 4
Ds = [5, 6, 7, 8]
Fs = [9, 10]
sp = 11
# Composition convention, using ordinary tuple concatenation
reads = [(), (1,), (1, 1)]
for a in [x1, x2] + Ds + [-d for d in Ds]:
    reads.extend([(a,), (1, a)])
for a in Fs:
    reads.extend([(a,), (1, a), (1, 1, a)])
for j in range(1, 12):
    reads.extend([(sp,) * j, (1,) + (sp,) * j])


def inv(w):
    return tuple(-a for a in reversed(w))


fixed = [(pp,)]
for rhs in [(1,), (1, pp)] + [(a, 1, pp) for a in (x1, -x1, x2, -x2)]:
    fixed.append(inv(rhs) + (pp, 1))
for a in [x1, x2] + Ds + Fs:
    fixed.append((-a, -1, a, 1))
assert [w[::-1] for w in reads] == list(r.READS)
assert [w[::-1] for w in fixed] == list(r.FIXED)
prefix = {w[:j] for w in reads + fixed for j in range(len(w) + 1)}
assert {w[::-1] for w in prefix} == set(net.PREFIX)
exts = {
    i: sorted((w for w in prefix if w and abs(w[-1]) == i), key=lambda w: (len(w), w[::-1]))
    for i in range(1, 12)
}
card = [len(v) for v in exts.values()]
assert card == [26, 6, 6, 8, 5, 5, 5, 5, 5, 5, 22]
R = 7
L = 15
radix = 2 * 31 * 2697
K = 2 * 11 + len(prefix) - 1 + len(prefix)
bits = 2 * 11 * 8 + 2 * (len(prefix) - 1) + 31 * 2697 * len(prefix)
h = 12 * sum(radix**k for k in card) + 1
G = 2 * 8**22 * 31 * 2697
Qmin = 1000 * (1 + 2 * h + 11 + K + R + G + 15 + sum(map(len, reads + fixed)))
assert 2**465 < Qmin <= 2**466
ell = 2 ** (466 * 70)
M = 2 ** (466 * 130)
assert net.Q_MIN == Qmin and net.SLOT_BITS == ell and net.M == M
assert net.HEIGHT == h and net.AUDIT_BITS == bits and net.K == K and net.PUBLIC_SIZE == G
# First output, public (excluding key), and binary pad excluding primary data
B = bits + 1 + (2 + 22 * 3) + (K + 15 + 1)
a, b = 2 * R + R, 2 * R + R - R  # W and cyclic pads with sigma subtracted
assert (a, b, B) == (21, 14, 8277769)
assert 2**16 < 31 * 2697 and (31 * 2697) ** 2 < 2**33
assert B + (a + b) * 60580 == 10398069
assert net.KEY == 83607 and len(prefix) == 99
# log(83607) belongs to (16,16.5), and the last term is below a half.
# Use Theta <= 4/3 and log_2(1+1/M) < 2/M.
assert 4 * (20 + 1) < M
assert net.ARRAY_BITS == 44 * h * ell and net.PACKED_BITS == 22 * h * ell
assert net.ARRAY_BITS + net.PACKED_BITS == 66 * h * ell
assert net.BINARY_PAD_BITS == 22 * h * ell + 219 + 15 + 1
print(
    "Composition paths, prefixes, radix, the exact capacity parameters and floor checked.",
    flush=True,
)


# Test all parser steps and all truth-table patterns, even inconsistent ones.
def prim(c, t, a, d):
    return r.Mark(1, 0, d, 1, 0, 1, c, t, a)


cases = 0
for c, d, t, a in product(range(1, 8), range(2), range(2), range(2)):
    x = prim(c, t, a, 0)
    cols = dict.fromkeys(r.READS, x)
    cs = bin(c)[3:] + str(d)
    op = int(cs, 2) if len(cs) == 3 else None
    cnew = 1 if op is not None else int("1" + cs, 2)
    for status in product(range(2), repeat=7):
        eq = dict(zip(r.FIXED, status + (1,) * 8))
        tnew, anew = t, a
        if op in (5, 6):
            tnew = int(t and (status[0] if op == 5 else not status[0]))
        if op == 7:
            tnew, anew = 1, int(t or a)
        required = 1 if op == 0 else 2 + op if op in (1, 2, 3, 4) else 2
        for i, bit, q in product(range(1, 8), range(2), range(2)):
            cols[1,] = prim(i, bit, q, d)
            expected = int(not (status[required] and (i, bit, q) == (cnew, tnew, anew)))
            assert r.payment_and_error(cols, eq) == (0, expected), (
                c,
                d,
                t,
                a,
                status,
                i,
                bit,
                q,
            )
            cases += 1
assert cases == 200704
print(cases, "local parser, command, and claim checks passed.", flush=True)


def refmask(rec, digits, positive):
    off = 1
    ans = []
    for i in range(1, 12):
        coeff = []
        for w in exts[i]:
            if positive:
                tgt = w if w[-1] > 0 else w[:-1]
            else:
                tgt = w[:-1] if w[-1] > 0 else w
            coeff.append(rec[tgt])
        u = off + sum(v * radix**r for r, v in enumerate(reversed(coeff)))
        b, c, z = (int(ch) for ch in format(digits[i - 1], "03b"))
        t = 4 * (u - 1) + 2 * c + z + 1
        w = [0] * 4
        w[c] = b * h
        w[1 - c] = t
        w[2 + z] = (1 - b) * h
        w[3 - z] = h - t
        ans.append(w)
        off += radix ** len(coeff)
    return ans


def rawpacked(mask):
    raw = set()
    pack = set()
    n = 0
    for i, row in enumerate(mask):
        for k, t in enumerate(row):
            for slot in {0, h - 1, max(0, t - 1), min(h - 1, t)}:
                for bit in (0, 1, ell - 1):
                    raw.add((((4 * i + k) * h) + slot) * ell + bit)
                    if slot < t:
                        pack.add((n + slot) * ell + bit)
            n += t
    return frozenset(raw), frozenset(pack)


rng = Random(321)
samples = 0
for j, copy, distort, e, dd in product((0, 1, 6, 7), range(2), range(2), range(2), range(8)):
    # Independently chosen records force all four possible point scores.
    rec = {w: rng.randrange(radix) for w in prefix}
    idle = r.Mark(0, 1)

    def put(w, m, rec=rec):
        rec[w] = rec[w] // 2697 * 2697 + r.INDEX[m]

    put((1,), idle)
    if j == 0:
        put((), prim(2, 0, 0, 0))  # beta=1, last digit=0
    if j == 6:
        put((), idle)
    if j in (1, 7):
        put((), r.Mark(2, 1))
        for k in range(2):
            put((9 + k,), r.Mark(2, 1, label=k if j == 7 else 0))
            put((1, 9 + k), r.Mark(2, 0))
            put((1, 1, 9 + k), idle)
    bitmap = sum(1 << k for k, w in enumerate(fixed) if rec[()] == rec[w])
    dec = bitmap ^ distort
    key = rng.randrange(radix // 2)
    left = tuple(rng.randrange(8) for _ in range(11))
    right = tuple((v ^ dd) for v in left)
    g = net.Public(left, right, rec[()] // (radix // 2), key, copy)
    xs = tuple(rng.randrange(8) for _ in range(22))
    ids = tuple(rec[w[::-1]] // (radix // 2) for w in net.PREFIX if w)
    keys = tuple((rec[w[::-1]] + key) % (radix // 2) for w in net.PREFIX)
    hid = xs + ids + keys
    row = refmask(rec, [dd] * 11, True)
    col = refmask(rec, [a ^ b for a, b in zip(xs[:11], xs[11:])], False)
    x, px = rawpacked(row)
    y, py = rawpacked(col)
    choices = left + right + (g.identifier,) * 98 + (key,) * 99
    ua = rng.getrandbits(K)
    va = rng.getrandbits(K)

    def audits(d, fp):
        return frozenset(
            (i, q)
            for i, (v, n) in enumerate(zip(d, net.GROUPS))
            for q in ([v, (v + 1) % n] if fp >> i & 1 else [(v + 1) % n])
        )

    u = audits(hid, ua)
    v = audits(choices, va)
    W = tuple(sz - 1 - rng.randrange(3) for sz in [M, M + 1] * (2 * R))
    X1 = net.First(net.Projection(x, u, W, e), y, v, dec)
    z = net.Packet(
        frozenset((0, ell - 1, 22 * h * ell - 1)),
        rng.getrandbits(K),
        rng.getrandbits(15),
        1,
        tuple(M * (M + 1) - rng.randrange(1, 7) for _ in range(R)),
    )
    X2 = net.Second(g, hid, z)
    fst, obs = net.evaluate(X1, X2)
    assert fst == X1.visible and obs.public == g and obs.primary == py and obs.audit == va
    bonus = []
    for k in range(7):
        m = M if k < j else M + 1
        raw = W[copy * 14 + 2 * k + (m - M)]
        bonus.append((z.bonus[k] + (M * (M + 1) // m) * raw) % (M * (M + 1)))
    expected = net.Packet(
        z.primary ^ px, z.audit ^ ua, z.declaration ^ dec, 1 ^ int(e and distort), tuple(bonus)
    )
    assert obs.encrypted == expected
    samples += 1
assert samples == 256
print(
    samples,
    "full one-step tables passed including all digits, both copies, all 4 scores and slot boundaries.",
    flush=True,
)
