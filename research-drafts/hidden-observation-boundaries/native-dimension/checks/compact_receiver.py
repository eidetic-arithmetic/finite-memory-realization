"""Compact reversed-encoding finite-receiver reduction (exact rational prototype)."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations_with_replacement

ALPHABET = "abABij"
HALF = Q(1, 2)

@dataclass
class Machine:
    initial: dict
    transitions: dict
    readout: list
    def column(self, word):
        col = self.readout
        for a in reversed(word):
            col = [sum(p*col[j] for j,p in row) for row in self.transitions[a]]
        return col
    def probability(self, word):
        col = self.column(word)
        return sum(p*col[i] for i,p in self.initial.items())

def constant(p):
    return Machine({0:Q(1)}, {a:[[(0,Q(1))]] for a in ALPHABET}, [Q(p)])

def clock(letters, factor=HALF):
    return Machine({0:Q(1)}, {a:[[(0,factor),(1,1-factor)] if a in letters else [(0,Q(1))],[(1,Q(1))]] for a in ALPHABET}, [Q(1),Q(0)])

def product(m,n):
    d=len(n.readout)
    return Machine({i*d+j:p*q for i,p in m.initial.items() for j,q in n.initial.items()},
      {a:[[(i*d+j,p*q) for i,p in r for j,q in s] for r in m.transitions[a] for s in n.transitions[a]] for a in ALPHABET},
      [p*q for p in m.readout for q in n.readout])

def mixture(parts):
    assert sum(w for w,m in parts)==1
    ini,trans,out={}, {a:[] for a in ALPHABET},[]
    for w,m in parts:
        offset=len(out)
        ini.update({offset+i:w*p for i,p in m.initial.items()})
        for a in ALPHABET:
            trans[a] += [[(offset+j,p) for j,p in row] for row in m.transitions[a]]
        out += m.readout
    return Machine(ini,trans,out)

def complement(m):
    return Machine(m.initial,m.transitions,[1-r for r in m.readout])

def frac(s):
    return sum((Q(int(c),8**k) for k,c in enumerate(s,1)),Q(0))

def affine_pair(h,g):
    """Simplex coordinates for (p,q) in conv{(0,0),(2,0),(0,2)}."""
    trans={}
    for a in ALPHABET:
        if a not in h:
            trans[a]=[[(i,Q(1))] for i in range(3)]
            continue
        z,t=frac(h[a]),frac(g[a]); l,m=Q(1,8**len(h[a])),Q(1,8**len(g[a]))
        rows=[]
        for p,q in [(0,0),(2,0),(0,2)]:
            u,v=(z+l*p)/2,(t+m*q)/2
            rows.append([(j,x) for j,x in enumerate((1-u-v,u,v)) if x])
        trans[a]=rows
    return Machine({0:HALF,2:HALF},trans,[Q(0),Q(2),Q(-2)])

def symmetric_square(m):
    states=list(combinations_with_replacement(range(len(m.readout)),2)); idx={s:i for i,s in enumerate(states)}
    initial={}
    for i,p in m.initial.items():
        for j,q in m.initial.items():
            k=idx[tuple(sorted((i,j)))]; initial[k]=initial.get(k,Q(0))+p*q
    trans={}
    for a,rows in m.transitions.items():
        rr=[]
        for i,j in states:
            row={}
            for k,p in rows[i]:
                for l,q in rows[j]:
                    v=idx[tuple(sorted((k,l)))];row[v]=row.get(v,Q(0))+p*q
            rr.append(sorted(row.items()))
        trans[a]=rr
    return Machine(initial,trans,[m.readout[i]*m.readout[j] for i,j in states])

def shifted_c(h,g):
    square=symmetric_square(affine_pair(h,g))
    square.readout=[HALF+r/16 for r in square.readout]
    # E[readout] = 1/2 + (s²-st+t²)/16.
    trans={a:[] for a in ALPHABET}
    controls=["a","b","ab"]
    rates=[Q(1,4),Q(1,4),HALF]
    for a in ALPHABET:
        trans[a]=[[(i,r),(3,1-r)] if a in controls[i] else [(i,Q(1))] for i,r in enumerate(rates)]+[[(3,Q(1))]]
    quadratic=Machine({0:Q(1,4),1:Q(1,4),2:HALF},trans,[Q(3,4),Q(3,4),Q(3,8),HALF])
    return mixture([(HALF,square),(HALF,quadratic)])

def gadgets(h,g):
    x,y=clock('A'),clock('B'); shift=shifted_c(h,g)
    common=product(product(x,y),shift)
    plus,minus=[],[]
    for z in (x,y):
        decision=mixture([(Q(1,4),product(z,z)),(HALF,common),(Q(1,4),constant(0))])
        plus.append((HALF,product(z,decision)))
        minus.append((HALF,product(z,complement(decision))))
    return mixture(plus),mixture(minus)

def bisimulation(m):
    labels={}; cls=[]
    for r in m.readout:
        if r not in labels: labels[r]=len(labels)
        cls.append(labels[r])
    while True:
        labels={}; nxt=[]
        for i,r in enumerate(m.readout):
            sig=[r]
            for a in ALPHABET:
                row={}
                for j,p in m.transitions[a][i]:
                    row[cls[j]]=row.get(cls[j],Q(0))+p
                sig.append(tuple(sorted(row.items())))
            sig=tuple(sig)
            if sig not in labels:labels[sig]=len(labels)
            nxt.append(labels[sig])
        if nxt==cls:return cls
        cls=nxt

def check():
    h={'i':'2','j':'25'}
    for g in ({'i':'5','j':'52'},{'i':'2','j':'52'}):
        plus,minus=gadgets(h,g)
        union=mixture([(Q(1,4),plus),(Q(1,4),minus),(Q(1,4),complement(plus)),(Q(1,4),complement(minus))])
        for row in sum([union.transitions[a] for a in ALPHABET],[]):
            assert sum(p for j,p in row)==1 and all(p>=0 for j,p in row)
        assert all(0<=r<=1 for r in union.readout)
        for w in ['', 'i','ii','j','ij','ji','AiB','abAjBi','iiAbaBij']:
            v=''.join(a for a in reversed(w) if a in h)
            hs,gs=''.join(h[a] for a in v),''.join(g[a] for a in v)
            p,q=frac(hs),frac(gs)+Q(1,8**len(gs))
            s,t,x,y=[HALF**w.count(a) for a in 'abAB']
            c=(s*s-s*t+t*t+(p-q)**2)/16
            f=(x*x+c*x*y+y*y)/4
            u,d=plus.probability(w),minus.probability(w)
            assert u+d==(x+y)/2 and u/(u+d)==f,(w,u/(u+d),f)
        print('raw',len(union.readout),'quotient',len(set(bisimulation(union))))

if __name__=='__main__':check()
