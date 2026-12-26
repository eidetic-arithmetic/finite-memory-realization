"""Exact path tests on a small odd-crossing table. No PSD rank claims."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from random import Random

from check import Model, letter


class Toy(Model):
    # Each crossing sees a bounded number of bits per side.
    # Use two free disagreements and enforce odd total parity in the third.
    def __init__(self, phases, rho):
        self.phases, self.rho, self.eta = phases, rho, Q(1, 3)
        self.B, self.L = 3, 4 * phases

    def score(self, bits):
        rows = []
        for h in range(self.phases):
            a, b, c, d = bits[4*h:4*h+4]
            rows.append((a ^ c, b ^ d, 1 ^ a ^ b ^ c ^ d))
        return sum(map(any, zip(*rows))) - 1 + self.rho


def path_value(model, slots):
    # States are flag signs, abort counters and successful-read terms.
    states = {("+",): Q(1, 2), ("-",): Q(1, 2)}
    B, D, rho = model.B, model.L, model.rho
    for slot in slots:
        local = []
        for op, sign, out in slot:
            nxt = defaultdict(Q)
            if op == "J":
                local = []
            elif op in ("0", "1"):
                local.append(int(op))
            for state, mass in states.items():
                kind = state[0]
                if kind == "read":
                    _, count, direction, label, split, found, mask, union, anchor = state
                    p = label % B if label >= 0 else label
                    if op == "C" and count == D:
                        assert found
                        pay = (1 if p == -1 else 1-rho) if p < 0 else (
                            union * (1-anchor) if label < B else 1-union)
                        nxt[("+" if sign*direction == 1 else "-",)] += mass * pay / B
                    elif op in ("0", "1", "N"):
                        if op != "N":
                            if count == D:
                                continue
                            bit = int(op)
                            if p == 2 or p == count % 2:
                                mask ^= bit
                            count += 1
                            if count % 4 == 0:
                                hit = mask ^ (p == 2)
                                union |= hit
                                if not split and not found:
                                    found, anchor = True, hit
                                    if p == -1:
                                        a, b, c, d = local[-4:]
                                        mass *= (a ^ c)+(b ^ d)+(1 ^ a ^ b ^ c ^ d)-1+rho
                                split, mask = False, 0
                        nxt["read", count, direction*sign, label, split, found, mask, union, anchor] += mass
                    continue
                if kind == "abort":
                    count = state[1]
                    if op in ("0", "1", "N"):
                        nxt["abort", min(D+1, count+(op != "N"))] += mass
                        continue
                    if op == "C" and count == D:
                        continue
                if op == "J":
                    nxt["abort", 0] += mass
                    for direction, p in [(1, -1), (-1, -2), *product((1, -1), range(B))]:
                        # Term type is independent of cumulative sign. For this
                        # test store it in a second label range.
                        label = p+B if direction < 0 and p >= 0 else p
                        nxt["read", 0, direction*sign, label, False, False, 0, 0, 0] += mass
                elif op == "F":
                    for val in (1, -1):
                        if kind in ("abort", "+" if val == 1 else "-"):
                            nxt[("+" if out*val == 1 else "-",)] += (
                                mass*(1+model.eta*val*sign)/(2 if kind == "abort" else 1))
                else:
                    nxt["+",] += mass/2
                    nxt["-",] += mass/2
            states = nxt
        boundary = defaultdict(Q)
        for state, mass in states.items():
            if state[0] == "read" and state[1] % 4:
                state = (*state[:4], True, *state[5:])
            boundary[state] += mass
        states = boundary
    return sum(mass for state, mass in states.items() if state[0] != "read")


def test():
    rng = Random(6719)
    count = 0
    alphabet = ([letter(op, s) for op, s in product("J01NC", (1, -1))]
                + [letter("F", s, o) for s, o in product((1, -1), repeat=2)])
    for m, rho in product((2, 3, 4), (Q(1, 2), Q(1))):
        model = Toy(m, rho)

        def compare(word, cuts):
            bounds = (0, *cuts, len(word))
            slots = [word[a:b] for a, b in zip(bounds, bounds[1:])]
            assert model.direct(slots)[0] == path_value(model, slots), slots

        def noise():
            return rng.choices(alphabet, k=rng.randrange(9))

        def payload():
            return [letter("J", -1), *[letter(rng.choice("01"), rng.choice((1, -1)))
                    for _ in range(model.L)], letter("C"), letter("F", 1, 1)]

        word = payload()
        for cuts in combinations_with_replacement(range(len(word)+1), m-1):
            compare(word, cuts)
            count += 1
        for _ in range(80):
            partial = payload()
            partial.insert(rng.randrange(1, model.L+2), letter(rng.choice("0NJCF"), -1, 1))
            word = noise() + partial + noise() + payload() + payload() + noise()
            compare(word, sorted(rng.choices(range(len(word)+1), k=m-1)))
            count += 1
    print(count, "exact word-path comparisons")


if __name__ == "__main__":
    test()
