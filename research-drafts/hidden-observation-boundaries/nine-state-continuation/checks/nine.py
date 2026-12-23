"""Exact nine-state check. Reuse only basic matrix routines and the tile encoding."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from receivers import Q, unit, close_space, tile, SCORES, dot, apply, product

if not __debug__:
    raise RuntimeError('enable assertions')
c, d = Q(1,6), Q(1,512)
D = [Q(0)]+[Q(1,3)]*6+[Q(1)]*2
R = [Q(j,3) for j in (0,0,1,1,1,0,0,0,1)]
start = [[x/9 for x in R]] + [[(x-y)/72 for x,y in zip(D,R)]]*8
initial = [c]*6+[c,c,Q(0)]
# Reduced signed vector = X and three coefficients of xy, y^2, -y^2 z.
read = [Q(x) for x in (0,1,0,0,-1,0,1,1,-1)]


def make(tiles):
    T, L = {}, {}
    for key in list(tiles)+list('MAB'):
        core = [unit(9,0)]
        signed = []
        if key in tiles:
            for row in tile(*tiles[key]):
                core.append([Q(0)]+row+[Q(0)]*2)
                signed.append(row+[row[2]+row[4],row[3]+row[5],row[5]])
        elif key=='M':
            for s in SCORES:
                h = [1-3*c-2*d*s,c,c+d*(s-1),c+d*(s-1),d,d]
                assert sum(h)==1 and min(h)>0 and sum(h[4:])<=Q(1,32)
                core.append([Q(0)]+[3*x/4 for x in h]+[Q(1,8)]*2)
                signed.append(h+[d*s,c,Q(0)])
        else:
            a,b = Q(1,1024), Q(1)
            if key=='B':
                a,b = b,a
            t = Q(1,32)
            for i in range(6):
                _,x,u,w,v,z = unit(6,i)
                r = [a*a*x,a*b*(u+(1-t)*v),b*b*(w+(1-t)*z),a*b*t*v,b*b*t*z]
                h = [1-sum(r)]+r
                assert min(h)>=0 and sum(h[4:])<=t
                core.append([1-a]+[a*y for y in h]+[Q(0)]*2)
                signed.append(h+[Q(0)]*3)
        if key in tiles or key=='M':
            core += [unit(9,0)]*2
            signed += [[Q(0)]*9]*3
        else:
            core += [[1-b]+[Q(0)]*6+[b,Q(0)],[1-b]+[Q(0)]*6+[b-b**3,b**3]]
            signed += [[m*x for x in unit(9,i)] for i,m in enumerate((a*b,b*b,b*b*t),6)]
        T[key], L[key] = core, signed
        assert len(signed)==len(core)==9 and all(sum(r)==1 and min(r)>=0 for r in core)
    plants = {key:[[x/9 for x in r] for r in zip(*m)] for key,m in T.items()}
    plants['S'] = start
    assert all(sum(r)<=1 and min(r)>=0 for m in plants.values() for r in m)
    return T,L,plants


def check(tiles):
    T,L,plants = make(tiles)
    # Verify D times the signed series equals the positive numerator on all words.
    def steps(w):
        for key in T:
            cols = [apply(w[i:i+9],L[key]) for i in range(0,81,9)]
            yield [t for row in zip(*(apply(col,T[key]) for col in zip(*cols))) for t in row]
    span = close_space([initial*9],steps)
    target = [a*t-b*(j<6) for a,b in zip(D,R) for j,t in enumerate(read)]
    assert all(dot(w,target)==0 for w in span)
    reach = close_space([initial],lambda w:(apply(w,m) for m in L.values()))
    # Clock-only translates of the unnormalized likelihoods and mass.
    columns = close_space([D,R,[Q(1)]*9],
                          lambda w:([dot(row,w) for row in T[k]] for k in 'AB'))
    assert len(columns)==9
    print("tiles",tiles,"comparison span",len(span),"signed reach",len(reach),
          "joint clock readout span",len(columns))
    n = 0
    for j in range(5):
        for w in product(plants,repeat=j):
            likelihood = [Q(1)]*9
            for key in reversed(w):
                likelihood = [dot(row,likelihood) for row in plants[key]]
            assert sum(likelihood)>0
            expected = [Q(1,9)]*9
            pre = w
            if 'S' in w:
                u = w.index('S')
                pre = w[:u]
                sig = initial
                run = w[u+1:]
                if 'S' in run:
                    run = run[:run.index('S')]
                for key in reversed(run):
                    sig = apply(sig,L[key])
                g = dot(sig,read)
                assert 0<g<1
                expected = [g]+[(1-g)/8]*8
            for key in reversed(pre):
                expected = apply(expected,T[key])
            assert expected==[x/sum(likelihood) for x in likelihood],w
            n += 1
    print("positive likelihood and all nine posterior coordinates:",n,"public words")


if __name__=='__main__':
    for ex in (dict(i=('0','00'),j=('1','01')), dict(i=('001','10'),j=('1100','011'))):
        check(ex)
    print("PASS for two specified instances, including interruptions and repeated starts")
