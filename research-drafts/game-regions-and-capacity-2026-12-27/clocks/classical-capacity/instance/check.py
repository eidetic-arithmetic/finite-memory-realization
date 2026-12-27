"""Independent finite checks for the rule and the full one-sided table.

Run with leancap-run python3 -B instance/check.py from the manuscript directory.
"""

from collections import defaultdict
from itertools import product
from random import Random

import network as net
from rule import (
    COLOURS,
    FIXED,
    IDLE,
    INDEX,
    NAMES,
    PAY,
    PAYMENT,
    PRIMARY,
    READS,
    SPACE,
    TREE,
    G,
    Mark,
    P,
    X,
    Y,
    payment_and_error,
)


def complete(images, n):
    """Fill each of a family of partial injections, and add the inverse maps."""
    perms = {}
    for name in NAMES:
        mapping = images[name]
        assert len(set(mapping.values())) == len(mapping)
        empty = sorted(set(range(n)) - mapping.keys())
        holes = sorted(set(range(n)) - set(mapping.values()))
        mapping.update(zip(empty, holes, strict=True))
        perms[name] = [mapping[v] for v in range(n)]
        perms[-name] = [None] * n
        for v, target in enumerate(perms[name]):
            perms[-name][target] = v
    return perms


def follow(perms, v, path):
    for a in path:
        v = perms[a][v]
    return v


def direct(perms, marks, v):
    return payment_and_error({w: marks[follow(perms, v, w)] for w in READS},
                             {w: follow(perms, v, w) == v for w in FIXED})


def simulate(word, n, second=None):
    """Finite-state trace with a rotation and a specified second generator."""
    if second is None:
        second = tuple((-j) % n for j in range(n))
    inverse = [0] * n
    for j, value in enumerate(second):
        inverse[value] = j
    states = []
    target = list(range(n))
    term, answer = [1] * n, [0] * n
    for k in range(len(word) + 1):
        if k and k % 3 == 0:
            op = int(word[k-3:k], 2)
            if op == 0:
                target = list(range(n))
            if op == 1:
                target = [(i + 1) % n for i in target]
            if op == 2:
                target = [(i - 1) % n for i in target]
            if op in (3, 4):
                mapping = second if op == 3 else inverse
                target = [mapping[i] for i in target]
            if op in (5, 6):
                term = [t & int((target[i] == i) == (op == 5)) for i, t in enumerate(term)]
            if op == 7:
                answer = [r | t for t, r in zip(term, answer)]
                term = [1] * n
        parser = int("1" + word[k-k % 3:k], 2)
        states.append((parser, target, term, answer))
    return states


def check_tree():
    """All 15 programs up to 3 bits, all records and every vertex."""
    height = 3
    m = 8 ** height
    space = 12 * m
    images = defaultdict(dict)
    marks = []
    records = {}

    def cycle(fields):
        start = len(marks)
        marks.extend(fields)
        positions = list(range(start, len(marks)))
        for x, y in zip(positions, positions[1:] + positions[:1]):
            images[G][x] = y
        return positions

    requests = defaultdict(list)
    for n in range(height + 1):
        count = m // 4 ** n
        for digits in product("01", repeat=n):
            word = "".join(digits)
            trace = simulate(word, count)
            beta = int(word[-1]) if word else 0
            batch = []
            for v in range(count):
                fields = [Mark(PRIMARY, int(i == 0), int(word[i-1]) if i else 0, beta,
                               v % 4, (v + 1) % 4, c, term[v], ans[v])
                          for i, (c, target, term, ans) in enumerate(trace)]
                batch.append(cycle(fields))
                if fields[-1].answer:
                    requests[word].append(batch[-1])
            records[word] = batch
            for v, row in enumerate(batch):
                for i, x in enumerate(row):
                    images[X][x] = batch[(v+1) % count][i]
                    images[Y][x] = batch[(-v) % count][i]
                    images[P][x] = batch[trace[i][1][v]][i]
                    if i < n:
                        for j, name in enumerate(TREE):
                            images[name][x] = records[word[:-1]][4*v + (j - beta) % 4][i]
    assert set(requests) == {"111"}
    for word, batch in requests.items():
        n = len(word)
        previous = batch
        for depth in reversed(range(n + 1)):
            rows = []
            for v in range(len(batch) // (2 ** (n - depth))):
                row = cycle([Mark(PAYMENT, int(i == 0), initial=int(depth == n),
                                  label=v % 2) for i in range(depth + 1)])
                rows.append(row)
                for i, x in enumerate(row):
                    if depth == n:
                        images[PAY[0]][x] = previous[v][i]
                    else:
                        for j, name in enumerate(PAY):
                            images[name][x] = previous[2*v+j][i]
            previous = rows
    assert len(marks) <= space
    marks.extend([COLOURS[0]] * (space - len(marks)))
    for v in range(m):
        group = list(range(v, space, m))
        for x, y in zip(group, group[1:] + group[:1]):
            images[SPACE][x] = y
    perms = complete(images, space)
    top = {row[0] for w, batch in records.items() if len(w) == height for row in batch}
    paid, bad = 0, set()
    for v in range(space):
        z, failure = direct(perms, marks, v)
        paid += z
        if failure:
            bad.add(v)
    assert bad == top and len(top) == m // 2 ** height
    assert paid == m // 8 ** height == 1
    return space, len(bad), paid


def check_parser(second):
    """Check all four-command words, including inverse distinguishability."""
    n = len(second)
    inverse = tuple(second.index(v) for v in range(n))
    count = 0
    for commands in product(range(8), repeat=4):
        word = "".join(format(c, "03b") for c in commands)
        result = simulate(word, n, second)
        # Check one local transition per possible program and point, including
        # pre-command bits with nontrivial preceding permutation and term.
        before, after = result[-2:]
        for v in range(n):
            def primary(i, info, v=v, word=word):
                c, _, term, answer = info
                return Mark(PRIMARY, 0, int(word[i - 1]), int(word[-1]),
                            0, 1, c, term[v], answer[v])
            x = primary(11, before)
            y = primary(12, after)
            colours = dict.fromkeys(READS, x)
            colours[G,] = y
            colours[G, G] = Mark(IDLE, 1)
            for a in TREE:
                colours[a, G] = Mark(IDLE, 1)
            fixed = dict.fromkeys(FIXED, 1)
            pos, new = before[1][v], after[1][v]
            fixed[P,] = int(v == pos)
            expected = (v, pos, (pos+1) % n, (pos-1) % n, second[pos], inverse[pos])
            for i, target in enumerate(expected, 1):
                fixed[FIXED[i]] = int(target == new)
            assert payment_and_error(colours, fixed) == (0, 0)
            colours[G,] = y._replace(answer=1-y.answer)
            assert payment_and_error(colours, fixed) == (0, 1)
            count += 1
    return count


def check_table():
    """Run the actual, unscaled table. Verify both full messages decode."""
    rng = Random(62541)
    packets = mismatches = digit_checks = 0
    lots = [net.M - 1, 0, 1, 123456789, (1 << (net.LOG_Q * 65)) + 5]
    assert net.LOG_Q == 466
    assert tuple(len(net.EXT[i]) for i in NAMES) == (26, 6, 6, 8, 5, 5, 5, 5, 5, 5, 22)
    assert net.K == 219 and net.AUDIT_BITS == 8277465
    for n in (1, 2, 3, 5):
        for trial in range(4):
            perms = complete({a: dict(enumerate(rng.sample(range(n), n))) for a in NAMES}, n)
            marks = [COLOURS[0], Mark(PAYMENT, 1, initial=1), COLOURS[4],
                     Mark(IDLE, 1), Mark(PAYMENT, 1, initial=0)][:n]
            records = [{w: follow(perms, v, w) for w in net.PREFIX} for v in range(n)]
            keys = [(v * len(COLOURS) + INDEX[marks[v]]) for v in range(n)]
            public = [net.Public(tuple(rng.randrange(8) for _ in NAMES),
                                 tuple(rng.randrange(8) for _ in NAMES),
                                 rng.randrange(2), rng.randrange(net.KEY), (v+trial) % 2)
                      for v in range(n)]
            # Encode the first inputs using only the fixed action and first message.
            first = []
            y_values = [set() for _ in range(n)]
            v_values = [set() for _ in range(n)]
            location = []
            for v in range(n):
                x = set()
                for i, a in enumerate(NAMES):
                    for chain in range(4):
                        for depth in (0, 1, net.HEIGHT//3, net.HEIGHT-1):
                            bit = rng.choice((0, net.SLOT_BITS - 1, rng.randrange(100)))
                            position = (i*4 + chain)*net.HEIGHT + depth
                            index = position*net.SLOT_BITS + bit
                            if rng.randrange(3):
                                x.add(index)
                                y_values[perms[a][v]].add(index)
                u = set()
                destination = []
                for i, size in enumerate(net.GROUPS):
                    if i < 2 * net.D:
                        target = perms[-NAMES[i % net.D]][v]
                        diff = 0
                    elif i < 2 * net.D + len(net.PREFIX) - 1:
                        w = net.PREFIX[1 + i - 2 * net.D]
                        target, diff = records[v][w], 0
                    else:
                        w = net.PREFIX[i + len(net.PREFIX) - net.K]
                        target, diff = v, keys[records[v][w]]
                    destination.append(target)
                    for index in {0, size-1, rng.randrange(size)}:
                        if rng.randrange(2):
                            u.add((i, index))
                            v_values[target].add((i, (index-diff) % size))
                location.append(destination)
                noise = tuple(rng.choice(lots + [net.M - 1 + (j % 2)]) for j in range(4 * net.R))
                declaration = sum((follow(perms, v, w) == v) << i for i, w in enumerate(FIXED))
                first.append((net.Projection(frozenset(x), frozenset(u), noise, 1), declaration))
            second, output = [], []
            for v, g in enumerate(public):
                original, bitmap = first[v]
                a = net.First(original, frozenset(y_values[v]), frozenset(v_values[v]), bitmap)
                shares = tuple(public[perms[-name][v]].left[i] for i, name in enumerate(NAMES))
                shares += tuple(public[perms[-name][v]].right[i] for i, name in enumerate(NAMES))
                ids = tuple(public[records[v][w]].identifier for w in net.PREFIX[1:])
                colours = tuple((g.key + keys[records[v][w]]) % net.KEY for w in net.PREFIX)
                hidden = shares + ids + colours
                record = net.unpack(g, hidden)
                z, bad = direct(perms, marks, v)
                j = 6 + z - 6*bad
                assert net.claims(record) == (bitmap, j)
                cosets = tuple(net.M + int(i < j) for i in range(net.R))
                pad = net.Packet(
                    frozenset([0, net.PACKED_BITS - 1, rng.randrange(net.PACKED_BITS)]),
                    rng.getrandbits(net.K), rng.getrandbits(net.L), rng.randrange(2),
                    tuple(rng.choice([0, size-1, rng.randrange(500)]) for size in cosets))
                b = net.Second(g, hidden, pad)
                one, two = net.evaluate(a, b)
                assert one == original
                assert two.public == g
                second.append(b)
                output.append(two)
                wrong = net.First(a.visible, a.y, a.v, bitmap ^ 1)
                _, report = net.evaluate(wrong, b)
                assert report.encrypted.flag != pad.flag
                mismatches += 1

            # Decode the second messages from only the observed words and code.
            for v, obs in enumerate(output):
                pad = obs.encrypted
                seen = set()
                for i, a in enumerate(NAMES):
                    mate = output[perms[a][v]]
                    seen.update(bit for bit in mate.primary if bit // (net.P * net.SLOT_BITS) == i)
                seen_audit = sum(output[target].audit & (1 << i)
                                 for i, target in enumerate(location[v]))
                bitmap = sum((follow(perms, v, w) == v) << i for i, w in enumerate(FIXED))
                z, bad = direct(perms, marks, v)
                j = 6 + z - 6 * bad
                recovered = net.Packet(
                    pad.primary ^ frozenset(seen), pad.audit ^ seen_audit,
                    pad.declaration ^ bitmap, pad.flag,
                    tuple(t % (net.M + int(i < j)) for i, t in enumerate(pad.bonus)))
                assert recovered == second[v].pad
                packets += 1
                digit_checks += len(recovered.bonus)
    return packets, mismatches, digit_checks


if __name__ == "__main__":
    print("Truncated tree (vertices, failed top heads, payment)", check_tree())
    print("Program checks including corruptions",
          check_parser((0, 2, 1)) + check_parser((1, 2, 0, 3, 4)))
    print("Exact table (messages, false declarations, bonus digits)", check_table())
