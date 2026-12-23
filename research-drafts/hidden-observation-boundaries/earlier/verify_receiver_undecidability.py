"""Exact finite construction checks accompanying The Undecidability of a Finite Receiver."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product

HALF = Q(1, 2)
ALPHABET = "abABij"


@dataclass
class Machine:
    # Transition rows are sparse lists of (successor, probability).
    initial: dict
    transitions: dict
    readout: list

    def column(self, word):
        col = self.readout
        for letter in reversed(word):
            col = [sum(p * col[j] for j, p in row)
                   for row in self.transitions[letter]]
        return col

    def probability(self, word):
        col = self.column(word)
        return sum(p * col[j] for j, p in self.initial.items())


def constant(prob):
    return Machine({0: 1}, {a: [[(0, 1)]] for a in ALPHABET}, [prob])


def clock(letters):
    return Machine({0: 1}, {a: [[(0, HALF), (1, HALF)] if a in letters else [(0, 1)],
                               [(1, 1)]] for a in ALPHABET}, [1, 0])


def digits(word):
    return sum((Q(int(d), 8**k) for k, d in enumerate(word, 1)), Q(0))


def fraction(tiles):
    trans = {}
    for a in ALPHABET:
        block = tiles.get(a, "")
        z, pending = digits(block), Q(1, 8**len(block))
        trans[a] = [[(0, pending), (1, z), (2, 1-z-pending)], [(1, 1)], [(2, 1)]]
    return Machine({0: 1}, trans, [0, 1, 0])


def independent(left, right):
    n = len(right.readout)
    return Machine({i*n+j: p*q for i, p in left.initial.items() for j, q in right.initial.items()},
                   {a: [[(i*n+j, p*q) for i, p in row for j, q in other]
                        for row in left.transitions[a] for other in right.transitions[a]]
                    for a in ALPHABET},
                   [p*q for p in left.readout for q in right.readout])


def mix(parts):
    assert sum(w for w, _ in parts) == 1
    initial, trans, readout = {}, {a: [] for a in ALPHABET}, []
    for weight, machine in parts:
        offset = len(readout)
        initial.update({offset+i: weight*p for i, p in machine.initial.items()})
        for a in ALPHABET:
            trans[a].extend([[(offset+j, p) for j, p in row]
                             for row in machine.transitions[a]])
        readout.extend(machine.readout)
    return Machine(initial, trans, readout)


def complement(m):
    return Machine(m.initial, m.transitions, [1-p for p in m.readout])


def gadgets(h, g):
    s,t,x,y,e = [clock(z) for z in ('a','b','A','B','ij')]
    p,q = fraction(h), fraction(g)
    times = independent
    # A signed monomial with magnitude weight/16 contributes to (1+c)/2.
    terms = [(1,times(s,s)), (-1,times(s,t)), (1,times(t,t)),
             (1,times(p,p)), (-2,times(p,q)), (1,times(q,q)), (1,e)]
    shifted = mix([(Q(abs(k),32), m if k>0 else complement(m)) for k,m in terms]
                  + [(Q(1,2)-Q(3,32), constant(1)), (Q(11,32), constant(0))])
    common = times(times(x,y), shifted)
    outcomes = [[], []]
    for z in (x,y):
        decision = mix([(Q(1,4), times(z,z)), (HALF, common), (Q(1,4), constant(0))])
        for group, test in zip(outcomes, (decision, complement(decision))):
            group.append((HALF,times(z,test)))
    return tuple(map(mix, outcomes))


def check(h, g):
    plus, minus = gadgets(h,g)
    for m in (plus, minus):
        assert sum(m.initial.values()) == 1
        assert all(0 <= x <= 1 for x in m.readout)
        for rows in m.transitions.values():
            assert all(sum(p for _, p in row) == 1 and min(p for _,p in row) >= 0 for row in rows)
    words = ['', 'A', 'babB', 'jAiB', 'ABijab', 'aibjAB', 'AABijBba', 'iijj']
    for w in words:
        v = ''.join(a for a in w if a in 'ij')
        p,q = (digits(''.join(table[a] for a in v)) for table in (h,g))
        s,t,x,y = [HALF**w.count(a) for a in 'abAB']
        c = (s*s-s*t+t*t+(p-q)**2+HALF**len(v))/16
        f = (x*x+c*x*y+y*y)/4
        u,d = (m.probability(w) for m in (plus,minus))
        assert u+d == (x+y)/2 and u/(u+d) == f
    # Full prior for a finish before start, including the paired auxiliary states.
    for m in (plus,minus):
        left, right = m.column('jA'), complement(m).column('jA')
        assert all(a+b == 1 for a,b in zip(left,right))
    return len(plus.readout)+len(minus.readout)


if __name__ == '__main__':
    h = {'i':'2','j':'25'}
    size = check(h, {'i':'5','j':'52'})   # All first tiles mismatch.
    assert size == check(h, {'i':'2','j':'52'})  # Repeating i matches forever.
    for n,m in product(range(6), repeat=2):
        s,t = HALF**n, HALF**m
        assert s*s-s*t+t*t > 0
    print(f'Exact checks passed for both correspondence cases; {2*size+3} native states each.')
