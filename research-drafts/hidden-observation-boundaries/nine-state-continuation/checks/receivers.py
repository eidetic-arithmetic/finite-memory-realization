"""Rational tests for the eleven-state receiver, including invariant-span checks.

Run with python3 checks/receivers.py. No third-party libraries or network needed.
"""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled")

V = [(Q(3,4), Q(0)), (Q(1), Q(1,4)), (Q(1,8), Q(7,8))]
PAIRS = [(0,0), (1,1), (2,2), (0,1), (0,2), (1,2)]
SCORES = [(V[i][0]-V[i][1])*(V[j][0]-V[j][1]) for i,j in PAIRS]
D = [Q(0)] + [Q(2,3)]*6 + [Q(1)]*4
R = [d*r for d,r in zip(D,[0,0,1,1,0,Q(1,2),Q(1,2),0,1,1,0])]


def unit(n,i):
    return [Q(k==i) for k in range(n)]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y) if a and b)


def apply(v,m):
    return [dot(v,c) for c in zip(*m)]


def bary(p,q):
    # v0,v1 share the diagonal difference 3/4, v2 has -3/4
    c = Q(1,2)-Q(2,3)*(p-q)
    b = 4*q-Q(7,2)*c
    a = 1-b-c
    assert min(a,b,c)>0 and apply([a,b,c],V)==[p,q]
    return [a,b,c]


def digit(s,x):
    for d in reversed(s):
        x = (x + [30,34][int(d)])/64
    return x


def tile(h,g):
    W = [bary(digit(h,p),digit(g,q)) for p,q in V]
    H = [[W[i][a]*W[j][b] + (a!=b)*W[i][b]*W[j][a] for a,b in PAIRS]
         for i,j in PAIRS]
    for (i,j),row in zip(PAIRS,H):
        delta = [digit(h,p)-digit(g,q) for p,q in V]
        assert dot(row,SCORES)==delta[i]*delta[j]
    return H


def model(tiles):
    # T acts on the core, L on the signed ten-dimensional row (lambda,k).
    T,L={},{}
    for d in list(tiles)+list('ABM'):
        C = [unit(11,0)]
        W = []
        for i in range(1,11):
            if d in 'AB':
                a,b = (Q(1,4),Q(1)) if d=='A' else (Q(1),Q(1,4))
                e = 1 if i<=6 else 7
                r = a if e==1 else b
                z,c,u,v = (unit(4,i-e) if i-e<4 else [Q(1,4)]*4)
                c,u,v = c*r*r,(u+v/2)*a*b,v*a*b/2
                row = [1-c-u-v,c,u,v]
                h = [1-r]+[Q(0)]*10
                h[e:e+4] = [r*x for x in row]
                if i<=6:
                    W.append(row+[Q(0)]*6)
            elif i>6:
                h = unit(11,0)
            elif d=='M':
                s = SCORES[i-1]
                quarter = Q(1,4)
                row = [Q(1,2)-s/16,quarter,Q(3,16)+s/16,Q(1,16)]
                h = [Q(0)]+[3*x/5 for x in row]+[Q(0)]*2+[2*x/5 for x in row]
                W.append(row+[Q(0)]*2+[quarter,quarter,s/16,Q(1,16)])
            else:
                row = tile(*tiles[d])[i-1]
                h = [Q(0)]+row+[Q(0)]*4
                z,c,u,v,j,k = row
                W.append(row+[c+(j+k)/4,Q(0),u+v+(j+k)/2,v+(j+k)/4])
            C.append(h)
        for i in range(4):
            f = [a*a,b*b,a*b,a*b/2][i] if d in 'AB' else Q(0)
            W.append([f*q for q in unit(10,6+i)])
        assert all(sum(h)==1 and min(h)>=0 for h in C)
        T[d], L[d] = C,W
    native = {d:[[t/11 for t in row] for row in zip(*m)] for d,m in T.items()}
    native['S'] = [[r/11 for r in R]] + [[(d-r)/110 for d,r in zip(D,R)]]*10
    assert all(min(h)>=0 and sum(h)<=1 for m in native.values() for h in m)
    return T,L,native


def close_space(seeds,steps):
    basis = {}
    todo = list(seeds)
    while todo:
        w = todo.pop()
        for i,b in basis.items():
            if w[i]:
                w = [x-w[i]*y for x,y in zip(w,b)]
        if not any(w):
            continue
        i = next(i for i,x in enumerate(w) if x)
        u = [x/w[i] for x in w]
        basis[i] = u
        todo.extend(steps(u))
    return list(basis.values())


def check(T,L,native):
    p = [Q(1,11)]*11
    b = [Q(1,6)]*6 + [Q(1,4)]*4
    s = [Q(0)]*6 + [Q(1),Q(1),Q(1),Q(-1)]
    # Reduced space for the exact identity (p T_w D)(b L_w s) - p T_w R = 0.
    # The first six signed coordinates sum to one on every actual word.
    def next_rows(row):
        for d in T:
            blocks = [apply(row[i:i+10],L[d]) for i in range(0,110,10)]
            m = [apply(v,T[d]) for v in zip(*blocks)]
            yield [x for u in zip(*m) for x in u]
    rhs = [d*j-r*(k<6) for d,r in zip(D,R) for k,j in enumerate(s)]
    basis = close_space([[x*y for x in p for y in b]],next_rows)
    assert all(dot(v,rhs)==0 for v in basis)
    reach = close_space([b],lambda v:(apply(v,m) for m in L.values()))
    obs = close_space([s],lambda v:([dot(row,v) for row in m] for m in L.values()))
    # Compare the complete posterior on short words, including the latch.
    def public(w):
        v = [Q(1)]*11
        for d in reversed(w):
            v = [dot(row,v) for row in native[d]]
        assert sum(v)>0
        return [x/sum(v) for x in v]

    count = 0
    for n in range(5):
        for w in product(native,repeat=n):
            expected = list(p)
            if 'S' in w:
                j = w.index('S')
                expected = [Q(0)] + [Q(1,10)]*10
                z = b
                tail = w[j+1:]
                if 'S' in tail:
                    tail = tail[:tail.index('S')]
                for d in reversed(tail):
                    z = apply(z,L[d])
                g = dot(z,s)
                assert 0<g<1
                expected = [g]+[(1-g)*x for x in expected[1:]]
                w0 = w[:j]
            else:
                w0 = w
            for d in reversed(w0):
                expected = apply(expected,T[d])
            assert public(w)==expected
            count+=1
    print("all ordinary words: cleared tensor span",len(basis),
          "signed reachable/observable",len(reach),len(obs),
          "full native words through length four",count)


def main():
    for p,q in product([Q(30,64),Q(35,64)],repeat=2):
        bary(p,q)
    print("triangle contains the full digit box strictly")
    for tiles in (dict(i=('0','00'),j=('1','01')),dict(i=('001','10'),j=('1100','011'))):
        print("tiles",tiles)
        T,L,native = model(tiles)
        check(T,L,native)
        if tiles['i']==('0','00'):
            # No nonempty finite match on i alone. Infinite agreement is exact.
            for k in range(1,7):
                y = [Q(1,6)]*6 + [Q(1,4)]*4
                for _ in range(k):
                    y = apply(y,L['i'])
                score = dot(y[:6],SCORES)
                assert 0<score<=Q(1,64**(2*k))
            print("no finite i-match: k=6 mixed score",score)
    print("PASS (exact rational instances; no decision claim from samples)")


if __name__=="__main__":
    main()
