"""Exact controls for alternating cut and matching payloads."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random


def switches(n):
    depth = n.bit_length() - 1
    assert n >= 2 and 1 << depth == n
    return tuple((v, v ^ (1 << d))
                 for d in (*range(depth), *reversed(range(depth - 1)))
                 for v in range(n) if not (v >> d) & 1)


def route(perm):
    """Return switch settings for the recursive Beneš network."""
    n = len(perm)
    if n == 2:
        return (perm[0],)
    inverse = {v: i for i, v in enumerate(perm)}
    color = {}
    for start in range(n):
        if start in color:
            continue
        pending = [(start, 0)]
        while pending:
            i, c = pending.pop()
            if i in color:
                assert color[i] == c
                continue
            color[i] = c
            pending.extend(((i ^ 1, 1-c), (inverse[perm[i] ^ 1], 1-c)))
    first, last = [0]*(n//2), [0]*(n//2)
    middle = [[0]*(n//2) for _ in range(2)]
    for i, j in enumerate(perm):
        c = color[i]
        first[i//2] = c ^ (i & 1)
        last[j//2] = c ^ (j & 1)
        middle[c][i//2] = j//2
    children = [flat_route(sub) for sub in middle]
    return tuple(first) + tuple(x for a, b in zip(*children) for x in (a,b)) + tuple(last)


def flat_route(perm):
    if len(perm) == 2:
        return (perm[0],)
    return route(perm)


def swap(v, edge, bit):
    a,b = edge
    return b if bit and v == a else a if bit and v == b else v


def trace(inputs, schedule, bits):
    for edge, bit in zip(schedule, bits, strict=True):
        inputs = tuple(swap(v, edge, bit) for v in inputs)
    return inputs


def cut_bits(U, n):
    assert len(U) % 2 == 1
    return tuple(int(v in U) for v in range(n-1))


def cut_decode(bits):
    return (*bits, 1 ^ (sum(bits) & 1))


def matching(n, bits, backwards):
    order = switches(n)[::-1]
    if not backwards:
        bits = bits[::-1]
    return tuple(trace((2*p,2*p+1),order,bits) for p in range(n//2))


def crossing(n, ubits, mbits, p, backwards):
    """Positive automaton for E and 1-E. Count all accepting paths exactly."""
    endpoints = (2*p,2*p+1)
    U = cut_decode(ubits)
    order = switches(n)
    if backwards:
        pair = trace(endpoints,order[::-1],mbits)
        return 1, U[pair[0]] ^ U[pair[1]]
    total = hits = 0
    for pair in combinations(range(n),2):
        if tuple(sorted(trace(pair,order,mbits))) == endpoints:
            total += 1
            hits += U[pair[0]] ^ U[pair[1]]
    return total, hits


def sides(phase, U, perm):
    n = len(perm)
    bits = flat_route(perm)
    b = len(bits)
    u = cut_bits(U,n)+(0,)*(b-(n-1))
    if phase % 2:
        return bits[::-1],u
    return u,bits


def phase_crossings(phase, n, block):
    b = len(block)//2
    either, other = block[:b],block[b:]
    u,m = (other,either) if phase % 2 else (either,other)
    U = cut_decode(u[:n-1])
    edges = matching(n,m,bool(phase%2))
    return tuple(U[a]^U[d] for a,d in edges)


def tests_of_routes():
    rng = Random(70014)
    tests = {}
    for n in (2,4,8):
        deterministic_samples = list(permutations(range(n))) if n <= 4 else [
            tuple(rng.sample(range(n), n)) for _ in range(92)]
        for perm in deterministic_samples:
            code = flat_route(perm)
            assert trace(tuple(range(n)), switches(n), code) == perm
        code_samples = list(product((0,1),repeat=len(switches(n)))) if n < 8 else [
            flat_route(p) for p in deterministic_samples]
        checked = 0
        for code in code_samples:
            forward = matching(n, code, False)
            assert forward == matching(n,code[::-1],True)
            for mask in range(1<<n):
                if mask.bit_count()%2 != 1 or (n==8 and mask % 3):
                    continue
                U = tuple(v for v in range(n) if (mask>>v)&1)
                ubits = cut_bits(U,n)
                u = cut_decode(ubits)
                crossed = 0
                for p,(a,b) in enumerate(forward):
                    hit = u[a]^u[b]
                    assert crossing(n,ubits,code,p,False) == (1,hit)
                    assert crossing(n,ubits,code[::-1],p,True) == (1,hit)
                    crossed += hit
                    checked += 1
                assert crossed%2 == 1
        tests[n] = (len(deterministic_samples),len(code_samples),checked)
    return tests


class Model:
    def __init__(self, n, phases, rho=F(1,32), eta=F(2,13)):
        self.n,self.phases,self.rho,self.eta = n,phases,rho,eta
        self.b = len(switches(n))
        self.B = n//2
        self.L = 2*phases*self.b
        assert 0 <= rho <= 1 and 0 < eta < 1

    def score(self,bits):
        assert len(bits) == self.L
        rows = [phase_crossings(h,self.n,bits[2*h*self.b:2*(h+1)*self.b])
                for h in range(self.phases)]
        return self.score_rows(rows)

    def score_rows(self,rows):
        union = tuple(map(any,zip(*rows)))
        value = sum(union)-1+self.rho
        assert 0 <= value <= self.B
        for row in rows:
            a = sum(row)-1+self.rho
            b = sum((not x) and hit for x,hit in zip(row,union))
            assert a >= 0 and a+b == value
        assert self.B-value == 1-self.rho+sum(not hit for hit in union)
        return value

    def direct(self,slots):
        a, y, z = F(1), None, F(0)
        for slot in slots:
            for op,sign,out in slot:
                if op == 'F':
                    a,y,z = a+sign*self.eta*z,None,out*(z+sign*self.eta*a)
                elif op == 'J':
                    y,z = ((),sign*a),F(0)
                elif op == 'C':
                    z = sign*y[1]*(2*self.score(y[0])/self.B-1) if y and len(y[0])==self.L else F(0)
                    y = None
                else:
                    assert op in ('0','1','N')
                    if y is not None:
                        bits = y[0] if op == 'N' else (*y[0],int(op))
                        y = (bits,sign*y[1]) if len(bits)<=self.L else None
                    z = F(0)
                assert a >= 0 and abs(z) <= a
                assert y is None or (abs(y[1]) <= a and z == 0)
        return a,y,z

    def factor_value(self,slots):
        """Independent positive evaluation through complete-phase witnesses."""
        flag = (F(1,2),F(1,2))
        payload = None
        for i,slot in enumerate(slots):
            for op,sign,out in slot:
                a = sum(flag)
                if op == 'F':
                    payload = None
                    plus,minus = (1+sign*self.eta)*flag[0], (1-sign*self.eta)*flag[1]
                    flag = (plus,minus) if out==1 else (minus,plus)
                elif op == 'J':
                    payload = ([],[],sign)
                    flag = (a/2,a/2)
                elif op == 'C':
                    plus = a/2
                    if payload is not None and len(payload[0]) == self.L:
                        bits, dates, s = payload
                        rows = [phase_crossings(h,self.n,bits[2*h*self.b:2*(h+1)*self.b])
                                for h in range(self.phases)]
                        complete = [h for h in range(self.phases)
                                    if dates[2*h*self.b] == dates[2*(h+1)*self.b-1]]
                        assert complete
                        h = complete[0]
                        u = sum(rows[h])-1+self.rho
                        u += sum((not rows[h][p]) and any(rows[j][p] for j in range(self.phases)
                                                         if j!=h) for p in range(self.B))
                        v = 1-self.rho+sum(not any(row[p] for row in rows) for p in range(self.B))
                        assert u>=0 and v>=0 and u+v==self.B
                        plus = a*(u if s*sign==1 else v)/self.B
                    flag = (plus,a-plus)
                    payload = None
                else:
                    flag = (a/2,a/2)
                    if payload is not None:
                        bits,dates,s = payload
                        if op != 'N':
                            bits.append(int(op))
                            dates.append(i)
                        payload = (bits,dates,s*sign) if len(bits)<=self.L else None
        return sum(flag),flag[0]-flag[1]


def letter(x,s=1,o=0):
    return x,s,o


def verify_reset():
    alphabet = [letter(op,s) for op,s in product(('J','0','1','N','C'),(1,-1))]
    alphabet += [letter('F',s,o) for s,o in product((1,-1),repeat=2)]
    assert len(alphabet)==14
    model = Model(4,1)
    vertices = [(((),-1),F(0)),(((),1),F(0)),(None,F(-1)),(None,F(1)),(None,F(0))]
    vertices += [((bits,s),F(0)) for bits in product((0,1),repeat=model.L) for s in (1,-1)]
    checks = 0
    for payload,z in vertices:
        raw = 0
        new_z = 0
        active = defaultdict(F)
        for op,sign,out in alphabet:
            a = 1+sign*model.eta*z if op=='F' else 1
            raw += a
            final = None
            if op=='F':
                nz = out*(z+sign*model.eta)
            elif op=='C':
                nz = sign*payload[1]*(2*model.score(payload[0])/model.B-1) if payload and len(payload[0])==model.L else 0
            else:
                nz = 0
                if op=='J':
                    final = ((),sign)
                elif payload is not None:
                    bits,ps = payload
                    bits = bits if op=='N' else (*bits,int(op))
                    if len(bits)<=model.L:
                        final = (bits,sign*ps)
            assert abs(nz)<=a and 1-model.eta<=a<=1+model.eta
            if final:
                active[final[0]] += final[1]
            new_z += nz
            checks += 1
        assert raw==14 and new_z==0 and not any(active.values())
    return checks


def tests_of_slots():
    rng = Random(774)
    checks = 0
    for n,phases in ((2,1),(4,1),(4,2),(4,3),(8,3),(8,4),(8,5)):
        model = Model(n,phases)
        for trial in range(16):
            bits = []
            for h in range(phases):
                perm = tuple(rng.sample(range(n),n))
                U = tuple(rng.sample(range(n),rng.choice(range(1,n,2))))
                bits.extend(x for side in sides(h,U,perm) for x in side)
            payload = [letter(str(x),rng.choice((-1,1))) for x in bits]
            word = [letter('J',-1),*payload,letter('C',-1),letter('F',1,1)]
            for _ in range(3):
                cuts = [0,*sorted(rng.choices(range(len(word)+1),k=phases-1)),len(word)]
                slots = [word[a:b] for a,b in zip(cuts,cuts[1:])]
                # Complete, partial, and aborted periods, with many resets in the same slot.
                slots[0] = [letter('C'), letter('J'),*payload[:3],letter('C'),
                            letter('F',-1,1),letter('J'),letter('J'),*slots[0]]
                slots[-1].extend([letter('J'),*payload[:2],letter('N')])
                mass,_,z = model.direct(slots)
                assert model.factor_value(slots) == (mass,z)
                # Keep some complete tests in the final state to test both coordinates.
                slots[-1] = slots[-1][:-4]
                mass,_,z = model.direct(slots)
                assert model.factor_value(slots) == (mass,z)
                checks += 2
    return checks


def tests_of_equal_lengths():
    rng = Random(350)
    tests = 0
    for n,m in ((4,1),(4,2),(4,3),(8,4),(8,5)):
        model = Model(n,m)
        for _ in range(20):
            U = tuple(rng.sample(range(n),rng.choice(range(1,n,2))))
            perm = tuple(rng.sample(range(n),n))
            pieces = [[letter(str(x)) for x in side] for h in range(m) for side in sides(h,U,perm)]
            slots = [[letter('J'),*pieces[0]]]
            slots += [[*pieces[2*h-1],*pieces[2*h]] for h in range(1,m)]
            h = rng.randint(1,9)
            slots += [[*pieces[-1],letter('C'),*([letter('F',1,1)]*h)]]
            length = max(map(len,slots))+2
            slots = [[letter('N')]*(length-len(word))+word for word in slots]
            assert all(len(word)==length for word in slots)
            rawmass,_,_ = model.direct(slots)
            a,b = (1+model.eta)**h,(1-model.eta)**h
            shift = model.B*b/(a-b)
            raw = model.B*rawmass/(a-b)
            expected = sum(phase_crossings(0,n,tuple(x for side in sides(0,U,perm) for x in side)))-1+model.rho+shift
            assert raw == expected
            tests += 1
    return tests


if __name__ == '__main__':
    print('Routes, switch configurations, endpoint tests:', tests_of_routes(), flush=True)
    print('Signed lattice vertex transitions:', verify_reset(), flush=True)
    print('Nonnegative slot evaluations:', tests_of_slots(), flush=True)
    print('Equal-length shifted matching entries:', tests_of_equal_lengths(), flush=True)
