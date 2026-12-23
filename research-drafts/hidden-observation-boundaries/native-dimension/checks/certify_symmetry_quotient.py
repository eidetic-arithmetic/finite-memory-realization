"""Universal exact certificates for the original finite-receiver construction.

Only Python's standard library is required.  Tile transitions are polynomials in
four indeterminates, rather than transitions for a few selected tile words.
Consequently every identity verified here holds for every correspondence input.

Run: python certify_symmetry_quotient.py
Output: symmetry_certificate.json beside this script.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path


EXP0 = (0, 0, 0, 0)


@dataclass(frozen=True)
class Poly:
    """Canonical polynomial over Q in dh, zh, dg, zg."""

    terms: tuple

    @staticmethod
    def of(value):
        if isinstance(value, Poly):
            return value
        value = Q(value)
        return Poly(((EXP0, value),)) if value else Poly(())

    @staticmethod
    def variable(index):
        e = tuple(int(i == index) for i in range(4))
        return Poly(((e, Q(1)),))

    def __add__(self, other):
        d = dict(self.terms)
        for e, c in Poly.of(other).terms:
            d[e] = d.get(e, Q(0)) + c
        return Poly(tuple(sorted((e, c) for e, c in d.items() if c)))

    __radd__ = __add__

    def __neg__(self):
        return Poly(tuple((e, -c) for e, c in self.terms))

    def __sub__(self, other):
        return self + (-Poly.of(other))

    def __rsub__(self, other):
        return Poly.of(other) + (-self)

    def __mul__(self, other):
        d = {}
        for e, a in self.terms:
            for f, b in Poly.of(other).terms:
                g = tuple(x + y for x, y in zip(e, f))
                d[g] = d.get(g, Q(0)) + a * b
        return Poly(tuple(sorted((e, c) for e, c in d.items() if c)))

    __rmul__ = __mul__

    def __bool__(self):
        return bool(self.terms)

    def evaluate(self, values):
        total = Q(0)
        for e, c in self.terms:
            for v, k in zip(values, e):
                c *= v ** k
            total += c
        return total

    def as_json(self):
        return [[list(e), str(c)] for e, c in self.terms]


ZERO, ONE = Poly.of(0), Poly.of(1)
HALF = Q(1, 2)
ALPHABET = "abABt"  # t denotes an arbitrary tile, not a fixed tile.
_mixture_id = 0


def sparse_add(row, j, p):
    row[j] = row.get(j, ZERO) + p
    if not row[j]:
        del row[j]


@dataclass
class Machine:
    initial: dict
    transitions: dict
    readout: list
    # Exact factor ordering plus disjoint-sum branch labels.
    meta: list


def constant(prob):
    return Machine({0: Q(1)}, {a: [{0: ONE}] for a in ALPHABET},
                   [Q(prob)], [((('constant', 0),), ())])


def clock(kind, letters):
    return Machine(
        {0: Q(1)},
        {a: [{0: Poly.of(HALF), 1: Poly.of(HALF)} if a in letters else {0: ONE},
             {1: ONE}] for a in ALPHABET},
        [Q(1), Q(0)], [(((kind, i),), ()) for i in range(2)])


def fraction(kind, variable_index):
    d, z = Poly.variable(variable_index), Poly.variable(variable_index + 1)
    return Machine(
        {0: Q(1)},
        {a: [{0: d, 1: z, 2: ONE-d-z}, {1: ONE}, {2: ONE}]
         if a == 't' else [{i: ONE} for i in range(3)]
         for a in ALPHABET},
        [Q(0), Q(1), Q(0)], [(((kind, i),), ()) for i in range(3)])


def independent(left, right):
    n = len(right.readout)
    trans = {}
    for a in ALPHABET:
        trans[a] = []
        for row in left.transitions[a]:
            for other in right.transitions[a]:
                out = {}
                for i, p in row.items():
                    for j, q in other.items():
                        sparse_add(out, i*n+j, p*q)
                trans[a].append(out)
    return Machine(
        {i*n+j: p*q for i, p in left.initial.items()
         for j, q in right.initial.items()},
        trans, [p*q for p in left.readout for q in right.readout],
        [(f+g, tuple(sorted(b+c))) for f, b in left.meta for g, c in right.meta])


def mix(parts):
    global _mixture_id
    assert sum(w for w, _ in parts) == 1
    tag = _mixture_id
    _mixture_id += 1
    initial, trans, readout, meta = {}, {a: [] for a in ALPHABET}, [], []
    for k, (weight, machine) in enumerate(parts):
        offset = len(readout)
        initial.update({offset+i: weight*p for i, p in machine.initial.items()})
        for a in ALPHABET:
            trans[a].extend([{offset+j: p for j, p in row.items()}
                             for row in machine.transitions[a]])
        readout.extend(machine.readout)
        meta.extend([(f, tuple(sorted(b+((tag, k),)))) for f, b in machine.meta])
    return Machine(initial, trans, readout, meta)


def complement(m):
    return Machine(m.initial, m.transitions, [1-p for p in m.readout], m.meta)


def gadgets():
    s,t,x,y,e = [clock(k,z) for k,z in zip('stxye', ('a','b','A','B','t'))]
    p,q = fraction('p',0), fraction('q',2)
    mul = independent
    terms = [(1,mul(s,s)), (-1,mul(s,t)), (1,mul(t,t)),
             (1,mul(p,p)), (-2,mul(p,q)), (1,mul(q,q)), (1,e)]
    shifted = mix([(Q(abs(k),32), m if k>0 else complement(m)) for k,m in terms]
                  + [(Q(13,32), constant(1)), (Q(11,32), constant(0))])
    common = mul(mul(x,y),shifted)
    outcomes = [[],[]]
    for z in (x,y):
        decision = mix([(Q(1,4),mul(z,z)), (HALF,common), (Q(1,4),constant(0))])
        for group,test in zip(outcomes,(decision,complement(decision))):
            group.append((HALF,mul(z,test)))
    return tuple(map(mix,outcomes))


def index_classes(keys):
    lookup = {}
    labels = [lookup.setdefault(k,len(lookup)) for k in keys]
    return labels


def classes(part):
    out = [[] for _ in range(max(part)+1)]
    for i,c in enumerate(part):
        out[c].append(i)
    return out


def aggregate(row,part):
    out = {}
    for j,p in row.items():
        sparse_add(out,part[j],p)
    return out


def signature(row):
    return tuple(sorted(row.items()))


def bisimulation(machine):
    part = index_classes(machine.readout)
    trace = [max(part)+1]
    while True:
        keys = [(machine.readout[i],
                 tuple(signature(aggregate(machine.transitions[a][i],part))
                       for a in ALPHABET))
                for i in range(len(machine.readout))]
        new = index_classes(keys)
        trace.append(max(new)+1)
        if new == part:
            return part,trace
        part = new


def quotient(machine,part,averaged=False):
    blocks = classes(part)
    for a in ALPHABET:
        for block in blocks:
            row = aggregate(machine.transitions[a][block[0]],part)
            assert sum(row.values(),ZERO) == ONE
            for i in block[1:]:
                # Universal polynomial form of T_a C = C Q_a.
                assert aggregate(machine.transitions[a][i],part) == row
    if not averaged:
        for block in blocks:
            assert len({machine.readout[i] for i in block}) == 1
    initial = {}
    for i,p in machine.initial.items():
        initial[part[i]] = initial.get(part[i],Q(0))+p
    readout = [sum((machine.readout[i] for i in block),Q(0))/len(block)
               for block in blocks]
    assert all(0<=r<=1 for r in readout)
    return Machine(initial,
                   {a:[aggregate(machine.transitions[a][block[0]],part)
                       for block in blocks] for a in ALPHABET},
                   readout, [])


def symmetry_partition(machine):
    """Verify the group action, then quotient with averaged readout.

    Averaging is essential: the gate of z(1-z^2) is distinguished in the
    unsymmetrized readout.  Its averaged readout at occupancy k is
    k/3 - 1_{k=3}; thus all values remain probabilities.
    """
    state_lookup = {key:i for i,key in enumerate(machine.meta)}
    assert len(state_lookup) == len(machine.meta)
    branches = {}
    for i,(f,b) in enumerate(machine.meta):
        branches.setdefault(b,[]).append(i)
    generators = 0
    for branch,indices in branches.items():
        factors = machine.meta[indices[0]][0]
        by_kind = {}
        for j,(kind,_) in enumerate(factors):
            by_kind.setdefault(kind,[]).append(j)
        for positions in by_kind.values():
            for j,k in zip(positions,positions[1:]):
                permutation = {}
                for i in indices:
                    ff = list(machine.meta[i][0])
                    ff[j],ff[k] = ff[k],ff[j]
                    permutation[i] = state_lookup[(tuple(ff),branch)]
                for i in indices:
                    si = permutation[i]
                    assert machine.initial.get(i,Q(0)) == machine.initial.get(si,Q(0))
                    for a in ALPHABET:
                        renamed = {permutation[v]:p
                                   for v,p in machine.transitions[a][i].items()}
                        # Universal equivariance identity P_sigma T = T P_sigma.
                        assert renamed == machine.transitions[a][si]
                generators += 1
    part = index_classes([(tuple(sorted(f)),b) for f,b in machine.meta])
    return part,generators


def json_machine(machine):
    return {
        'initial':[[i,str(p)] for i,p in sorted(machine.initial.items())],
        'readout':[str(p) for p in machine.readout],
        'transitions':{a:[[[j,p.as_json()] for j,p in sorted(row.items())]
                           for row in machine.transitions[a]] for a in ALPHABET}}


def main():
    plus,minus = gadgets()
    assert len(plus.readout) == len(minus.readout) == 708
    pair = mix([(HALF,plus),(HALF,minus)])
    all_four = mix([(Q(1,4),m) for m in
                    (plus,minus,complement(plus),complement(minus))])

    symmetry,generators = symmetry_partition(all_four)
    symmetric = quotient(all_four,symmetry,averaged=True)
    assert len(symmetric.readout) == 1728

    common_part,common_trace = bisimulation(pair)
    common = quotient(pair,common_part)
    assert len(common.readout) == 55

    full_part,full_trace = bisimulation(all_four)
    full = quotient(all_four,full_part)
    assert len(full.readout) == 110

    # Complement is an exact involution on the quotient classes.
    old_complement = list(range(1416,2832)) + list(range(0,1416))
    blocks = classes(full_part)
    involution = [full_part[old_complement[block[0]]] for block in blocks]
    for k,block in enumerate(blocks):
        assert all(full_part[old_complement[i]] == involution[k] for i in block)
        kk = involution[k]
        assert involution[kk] == k
        assert full.readout[k]+full.readout[kk] == 1
        for a in ALPHABET:
            reflected = {involution[j]:p for j,p in full.transitions[a][k].items()}
            assert reflected == full.transitions[a][kk]
    assert all(k!=kk for k,kk in enumerate(involution))

    # Separate selector initial laws on the universal 110-state machine.
    initial_laws=[]
    for offset,m in ((0,plus),(708,minus)):
        d={}
        for i,p in m.initial.items():
            j=full_part[offset+i]
            d[j]=d.get(j,Q(0))+p
        assert sum(d.values()) == 1
        initial_laws.append([[j,str(p)] for j,p in sorted(d.items())])

    absorbers = [i for i,r in enumerate(full.readout) if r==1
                 and all(full.transitions[a][i] == {i:ONE} for a in ALPHABET)]
    assert absorbers
    report={
        'parameter_order':['dh','zh','dg','zg'],
        'parameter_domain':'dh,zh,dg,zg >= 0; dh+zh <= 1; dg+zg <= 1',
        'original_machine_states':708,
        'original_native_states':2835,
        'initialized_symmetry_native_states':len(symmetric.readout)+3,
        'symmetry_generators_verified':generators,
        'symmetry_partition':symmetry,
        'common_bisimulation_trace':common_trace,
        'common_machine_states':len(common.readout),
        'paired_common_native_states':2*len(common.readout)+3,
        'joint_bisimulation_trace':full_trace,
        'joint_machine_states':len(full.readout),
        'shared_sink_native_states':len(full.readout)+2,
        'joint_partition':full_part,
        'complement_involution':involution,
        'accepting_absorber':absorbers[0],
        'selector_initial_laws':initial_laws,
        'universal_quotient':json_machine(full),
        'scope':'Exact rational polynomial identities for every tile input; no claim of globally minimal positive realization.'}
    serialized=json.dumps(report,sort_keys=True,indent=2)+'\n'
    path=Path(__file__).with_name('symmetry_certificate.json')
    path.write_text(serialized)
    digest=hashlib.sha256(serialized.encode()).hexdigest()
    print(json.dumps({k:report[k] for k in (
        'original_native_states','initialized_symmetry_native_states',
        'symmetry_generators_verified','common_bisimulation_trace',
        'paired_common_native_states','joint_bisimulation_trace',
        'shared_sink_native_states')},indent=2))
    print(f'certificate_sha256: {digest}')
    print(f'certificate: {path}')


if __name__=='__main__':
    main()
