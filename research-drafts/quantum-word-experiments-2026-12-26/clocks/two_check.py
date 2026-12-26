"""Exact finite checks for two.tex, using only the Python standard library."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod

eps = F(1, 10)
low, high = 1 - eps, 1 + eps
r, beta, gamma = F(1, 100), F(1, 4), F(3, 32)
fresh, dead, error = "fresh", "dagger", "error"
q0 = ("header", 0, 0, 0)


def c(sign):
    return 1 + eps * sign


def advance(state, bit):
    """Seven classical accumulator states. Commands i=1,2 append i modulo 7."""
    if state == fresh:
        return q0
    if state == error:
        return error
    phase, run, j, k = state
    if phase == "header":
        if bit != "ABB"[run]:
            return error
        return ("header", run + 1, j, k) if run < 2 else ("select", 0, j, k)
    if phase == "select":
        if bit == "A":
            return ("select", run + 1, j, k) if run < 3 else error
        return ("data", 0, run, k) if run in (2, 3) else error
    if phase == "data":
        if bit == "A":
            return ("data", min(6, run + 1), j, k)
        if run == 0:
            return ("end", 0, j, k)
        if run < 4:
            return error
        if run < 6:
            k = (3 * k + run - 3) % 7
        return "data", 0, j, k
    assert phase == "end"
    return ("test", 0, j, k) if bit == "B" else error


def read(state):
    if isinstance(state, tuple) and state[0] == "test":
        return F(state[3] if state[2] == 2 else 6 - state[3], 6)
    return None


def physical(column, bit):
    sign, phase, state = column
    target = sign if bit == "B" else -sign
    total = c(-target)
    out = defaultdict(F)
    if phase != "Y" and bit == "B":
        out[target, "X", fresh] += r / c(sign)
    if phase == "Y":
        if state != dead:
            out[target, "X", state] += total
        elif bit == "A":
            out[target, "X", fresh] += 7 * r / c(target)
    if phase == "X":
        g = read(state)
        if g is not None:
            out[-target, "P", None] += c(sign) * beta * g
        else:
            rate = beta if bit == "B" or state == fresh else 1
            out[target, "Y", advance(state, bit)] += c(sign) * rate
            if bit == "B" and state != fresh:
                out[target, "Y", dead] += c(sign) * gamma
    out[target, "P", None] += total - sum(out.values())
    assert all(value >= 0 for value in out.values())
    return out


def clean(x):
    return {k: v for k, v in x.items() if v}


def project(weights):
    row = defaultdict(F)
    for (sign, phase, state), weight in weights.items():
        row["m"] += weight
        row["z"] += sign * weight
        if phase == "X":
            row["X", state] += sign * c(sign) * weight
        if phase == "Y":
            row["Y", state] += sign * weight
    return clean(row)


def visible(x, bit):
    # Equations (2)--(3), applied as sparse linear maps
    d = 1 if bit == "B" else -1
    m, z = x["m"], x.get("z", 0)
    out = defaultdict(F, m=m - d * eps * z, z=d * z - eps * m)
    if bit == "B":
        out["X", fresh] += r * z
    for key, weight in x.items():
        if isinstance(key, str):
            continue
        phase, state = key
        if phase == "Y":
            if state != dead:
                out["X", state] += d * high * low * weight
            if bit == "B" or state == dead:
                out["X", fresh] -= (1 if bit == "B" else 7) * r * weight
        elif read(state) is not None:
            out["z"] -= 2 * d * weight * beta * read(state)
        else:
            out["Y", advance(state, bit)] += d * weight * (
                beta if state == fresh or bit == "B" else 1)
            if bit == "B" and state != fresh:
                out["Y", dead] += gamma * weight
    return clean(out)


def average(row):
    out = defaultdict(F)
    for bit in "AB":
        for key, weight in visible(row, bit).items():
            out[key] += weight / F(2)
    return clean(out)


def initial(sign):
    if sign == 1:
        return {(sign, "P", None): low / 2}
    t = r * eps / (2 * low)
    return {(sign, "P", None): high / 2 - t, (sign, "X", fresh): t}


def check_projection():
    e = {"m": 1, "z": -eps, ("X", fresh): -r * eps / 2}
    assert e == project({**initial(1), **initial(-1)}) == average(e)
    pending = list(initial(1)) + list(initial(-1))
    seen = set()
    for col in pending:
        if col in seen:
            continue
        seen.add(col)
        row = project({col: F(1)})
        assert average(average(row)) == e, (col, average(row), average(average(row)), e)
        for bit in "AB":
            physical_step = physical(col, bit)
            assert project(physical_step) == visible(row, bit)
            pending.extend(clean(physical_step))
    return len(seen)


def run(sign, word, prefix_len):
    weights = initial(sign)
    launched = F()
    tests = set()
    for i, bit in enumerate(word):
        out = defaultdict(F)
        for col, mass in weights.items():
            if col[1] == "X" and read(col[2]) is not None:
                tests.add((i, read(col[2])))
            for nxt, prob in physical(col, bit).items():
                out[nxt] += prob * mass
                if i == prefix_len - 1 and nxt[1:] == ("X", fresh):
                    launched += prob * mass
        weights = clean(out)
    return sum(p for col, p in weights.items() if col[0] == -1), \
        sum(weights.values()), launched, tests


def encode(logical):
    return "".join(b + "A" for b in logical)


def check_signal():
    num = 0
    for n, j, runs in product((4, 7), (2, 3), [()] + list(product((4, 5, 8), repeat=2))):
        logical = "ABB" + "A" * j + "B" + "".join(
            "A" * t + "B" for t in runs) + "BB"
        q = len(runs) + 5
        p = logical.count("A") + 1
        word = "B" * n + "AA" + encode(logical) + "B"
        tail = 5
        k = 0
        for t in runs:
            if t < 6:
                k = (3 * k + t - 3) % 7
        g = F(k if j == 2 else 6 - k, 6)
        minus, total, launched, tests = run(-1, word, n)
        assert r / (4 * low) <= launched / high**n <= r / (2 * low)
        coefficient = launched * (high * low)**p * beta**2 * high * prod(
            beta * c((-1)**i)**2 for i in range(1, q + 1))
        assert minus == coefficient * g
        extended = word + "B" * tail
        m2, t2, _, tests2 = run(-1, extended, n)
        _, t3, _, tests3 = run(+1, extended, n)
        assert tests == tests2 == tests3 == {(len(word) - 1, g)}
        assert m2 == minus * high**tail
        assert t2 == m2 + (total - minus) * low**tail
        assert t3 <= low**n * (high * low)**p * high**(2*q + 1 + tail)
        assert (t2 + t3) / (coefficient * high**tail) >= g
        num += 1
    return num


def check_padding():
    num = 0
    for n, tail, j in product((4, 20), (1, 17), (2, 3)):
        p_set, q_set = set(), set()
        for words in product(("", "1", "21", "12"), repeat=3):
            slots = []
            for i, commands in enumerate(words):
                start = ("B" * n + "AA" + encode("ABB" + "A"*j + "B")
                         if i == 0 else "")
                end = encode("BB") + "B"*(tail+1) if i == 2 else ""
                runs = [int(x) + 3 for x in commands] + [6] * (4 - len(commands))
                pad = 64 - (len(start)+len(end))//2 - sum(t+1 for t in runs)
                assert pad >= 0
                runs[-1] += pad
                slot = start + encode("".join("A"*t + "B" for t in runs)) + end
                assert len(slot) == 128
                slots.append(slot)
            w = "".join(slots)
            p_set.add(w.count("A"))
            q_set.add(w.count("B"))
            # Check header uniqueness directly at every possible launch position.
            assert [i for i in range(len(w)) if w[i:i+8:2] == "ABBA"] == [n+2]
            num += 1
        assert len(p_set) == len(q_set) == 1
    return num


if __name__ == "__main__":
    print("Checked physical states and two-step resets:", check_projection())
    print("Checked exact signals and test positions:", check_signal())
    print("Checked equal-length encodings:", check_padding())
