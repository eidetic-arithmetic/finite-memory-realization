"""21-state native construction using a strictly positive good-case sampler.

The target uses c=((p-q)^2-st)/16, with s²=x,t²=y. Its unconditional
shifted realization needs only six fraction states and two clock states.
Every calculation below is exact rational arithmetic.
"""
from fractions import Fraction as Q
from native_50_receiver import Machine,build_inner,tile_parameters,fraction,addto


def build_shifted(parameters):
    original=build_inner(parameters);tr={}
    for a in ['A','B']+list(parameters):
        rows=original.transitions[a][:6]
        rows=rows+([{6:Q(1,2),7:Q(1,2)}] if a in 'AB' else [{6:Q(1)}])+[{7:Q(1)}]
        tr[a]=rows
    initial={0:Q(1,8),2:Q(1,4),5:Q(1,8),6:Q(1,2)}
    readout=original.readout[:6]+[Q(7,16),Q(1,2)]
    return Machine(initial,tr,readout)


def build_joint(parameters):
    inner=build_shifted(parameters)
    tr={};names=['zero'];rp=[Q(0)];rm=[Q(0)];nu={}
    for group,z in enumerate(('x','y')):
        base=1+10*group
        names += [z+':Z',z+':C']+[z+':H:'+str(i) for i in range(8)]
        rp += [Q(0),Q(1)]+inner.readout
        rm += [Q(1),Q(0)]+[1-r for r in inner.readout]
        nu[base]=Q(1,8);nu[base+1]=Q(1,8)
        for i,p in inner.initial.items():nu[base+2+i]=p/4
    assert len(rp)==21 and sum(nu.values())==1
    for a,H in inner.transitions.items():
        rx=Q(1,4) if a=='A' else Q(1);ry=Q(1,4) if a=='B' else Q(1)
        rows=[{0:Q(1)}]
        for group in range(2):
            base=1+10*group;rho=rx if group==0 else ry;gamma=rho*rx*ry
            rows += [{base:rho,0:1-rho},
                     {base+1:rho**3,base:rho-rho**3,0:1-rho}]
            for i in range(8):
                row={base:rho-gamma,0:1-rho}
                for j,p in H[i].items():addto(row,base+2+j,gamma*p)
                rows.append(row)
        tr[a]=[{j:p for j,p in row.items() if p} for row in rows]
    return Machine(nu,tr,rp),rm,names


def build_native(parameters):
    joint,rm,names=build_joint(parameters);rp=joint.readout;tr={}
    for a,rows in joint.transitions.items():
        out=[{} for _ in range(21)]
        for i,row in enumerate(rows):
            for j,p in row.items():out[j][i]=p*Q(1,21)
        tr[a]=out
    tr['S']=[{j:p/11 for j,p in enumerate(rp) if p}]
    tr['S'] += [{j:p/220 for j,p in enumerate(rm) if p} for _ in range(20)]
    readout=[joint.initial.get(i,Q(0)) for i in range(21)]
    tr['C']=[{2:r} if r else {} for r in readout]
    return Machine({i:Q(1,21) for i in range(21)},tr,readout),joint,rm,names


def likelihoods(machine,word,terminal=None):
    col=list(terminal) if terminal is not None else [Q(1)]*len(machine.readout)
    for a in reversed(word):
        col=[sum(p*col[j] for j,p in row.items()) for row in machine.transitions[a]]
    return col


def smoke_check():
    h={'i':'2','j':'25'}
    for g in ({'i':'5','j':'52'},{'i':'2','j':'52'}):
        native,joint,rm,names=build_native(tile_parameters(h,g));inner=build_shifted(tile_parameters(h,g))
        assert sum(joint.readout)==Q(83,8) and sum(rm)==Q(77,8)
        assert sum(native.transitions['S'][0].values())==Q(83,88)
        assert all(sum(row.values())==Q(77,1760) for row in native.transitions['S'][1:])
        for a,rows in native.transitions.items():
            assert len(rows)==21
            assert all(all(p>=0 for p in row.values()) and sum(row.values())<=1 for row in rows)
            if a not in 'SC':assert all(sum(row.get(j,0) for row in rows)==Q(1,21) for j in range(21))
        for w in ('','i','ij','ji','ABij','jAiB','AABiijBB','AAABBBjii'):
            v=''.join(a for a in w if a in h)
            hs=''.join(h[a] for a in v);gs=''.join(g[a] for a in v)
            p,q=fraction(hs),fraction(gs)+Q(1,8**len(gs))
            s,t=[Q(1,2)**w.count(a) for a in 'AB'];x,y=s*s,t*t
            c=((p-q)**2-s*t)/16;F=(x*x+c*x*y+y*y)/4
            col=likelihoods(native,'S'+w+'C');assert col[0]/sum(col)==F
            u=sum(joint.column(w[::-1]));vm=sum(Machine(joint.initial,joint.transitions,rm).column(w[::-1]))
            G=u/(u+vm);assert u+vm==10*(x+y)
            Ufrac=sum(inner.column(w[::-1])[:6])
            assert G==(x*x+y*y+x*y*(Ufrac-s*t/16))/10
            col=likelihoods(native,'S'+w);assert col[0]/sum(col)==G
            assert sum(likelihoods(native,w))==21*Q(1,21)**len(w)
            assert sum(likelihoods(native,w+'C'))==Q(1,21)**len(w)
            before=likelihoods(native,'S'+w);after=likelihoods(native,'S'+w+'SijC')
            assert [p/sum(before) for p in before]==[p/sum(after) for p in after]
            prefix='Aj'
            mu=[p*21**len(prefix)/20 for p in likelihoods(native,prefix,[Q(0)]+[Q(1)]*20)]
            assert sum(mu)==1 and mu[0]>0
            for suffix,prob in ((w,G),(w+'C',F),(w+'SijC',G)):
                actual=likelihoods(native,prefix+'S'+suffix);total=sum(actual)
                expected=[(prob if i==0 else 0)+(1-prob)*mu[i] for i in range(21)]
                assert [p/total for p in actual]==expected
        for w in ('CC','CSC','SCC','CSCCSC','CSASBiC','SSSS','SiS','SASBCS'):
            assert sum(likelihoods(native,w))>0
    print('21-state exact checks passed for both correspondence cases.')


if __name__=='__main__':smoke_check()
