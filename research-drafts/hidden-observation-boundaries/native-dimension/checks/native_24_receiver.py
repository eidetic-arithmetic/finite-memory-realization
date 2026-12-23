"""Exact 24-state native receiver using unequal tied clock rates.

The A control halves the inner s clock and quarters the outer x clock;
B similarly updates t and y. Thus s*s=x and t*t=y. The joint stochastic
core has two nonnegative readouts, which may take the value 2. The native
start rows scale those readouts, so native transition probabilities remain
at most one. All arithmetic is rational and only the standard library is
needed, together with native_50_receiver.py in this directory.
"""
from fractions import Fraction as Q
from native_50_receiver import Machine,build_inner,tile_parameters,fraction,addto


def build_joint(parameters):
    inner=build_inner(parameters)
    tr={};names=['zero'];rp=[Q(0)];rm=[Q(0)];nu={0:Q(23,128),23:Q(1,128)}
    frac=inner.readout[:6]
    for group,z in enumerate(('x','y')):
        base=1+11*group
        names += [z+':Z',z+':C']+[z+':F:'+str(i) for i in range(6)]+[z+':D',z+':E',z+':N']
        rp += [Q(0),Q(1)]+frac+[Q(1),Q(1),Q(0)]
        rm += [Q(2),Q(0)]+[1-r for r in frac]+[Q(0),Q(0),Q(1)]
        nu.update({base:Q(11,128),base+1:Q(1,8),base+8:Q(7,128),
                   base+9:Q(1,128),base+10:Q(1,128)})
        for i,p in inner.initial.items():
            if i<6:nu[base+2+i]=p/4
    names.append('shared:K');rp.append(Q(2));rm.append(Q(0))
    assert len(rp)==24 and sum(nu.values())==1
    for a in ['A','B']+list(parameters):
        F=inner.transitions[a]
        rx=Q(1,4) if a=='A' else Q(1)
        ry=Q(1,4) if a=='B' else Q(1)
        kappa=Q(1,2) if a in 'AB' else Q(1)
        rows=[{0:Q(1)}]
        for group in range(2):
            base=1+11*group;rho=rx if group==0 else ry;gamma=rho*rx*ry
            rows += [{base:rho,0:1-rho},
                     {base+1:rho**3,base:(rho-rho**3)/2,0:1-(rho+rho**3)/2}]
            for i in range(6):
                row={base:(rho-gamma)/2,0:1-(rho+gamma)/2}
                for j,p in F[i].items():addto(row,base+2+j,gamma*p)
                rows.append(row)
            rows.append({base+8:gamma,base:(rho-gamma)/2,0:1-(rho+gamma)/2})
            eta=gamma*rho
            rows.append({base+9:eta,base:(rho-eta)/2,0:1-(rho+eta)/2})
            rows.append({base+10:gamma*kappa,base+8:gamma*(1-kappa),
                         base:(rho-gamma)/2,0:1-(rho+gamma)/2})
        eta=(rx*ry)**2
        rows.append({23:eta,1:(rx-eta)/2,12:(ry-eta)/2,0:1-(rx+ry)/2})
        tr[a]=[{j:p for j,p in row.items() if p} for row in rows]
    return Machine(nu,tr,rp),rm,names


def build_native(parameters):
    joint,rm,names=build_joint(parameters)
    rp=joint.readout;tr={}
    for a,rows in joint.transitions.items():
        out=[{} for _ in range(24)]
        for i,row in enumerate(rows):
            for j,p in row.items():out[j][i]=p*Q(1,24)
        tr[a]=out
    tr['S']=[{j:p/15 for j,p in enumerate(rp) if p}]
    tr['S'] += [{j:p/345 for j,p in enumerate(rm) if p} for _ in range(23)]
    readout=[joint.initial.get(i,Q(0)) for i in range(24)]
    tr['C']=[{2:r} if r else {} for r in readout]
    return Machine({i:Q(1,24) for i in range(24)},tr,readout),joint,rm,names


def likelihoods(machine,word,terminal=None):
    col=list(terminal) if terminal is not None else [Q(1)]*len(machine.readout)
    for a in reversed(word):
        col=[sum(p*col[j] for j,p in row.items()) for row in machine.transitions[a]]
    return col


def smoke_check():
    h={'i':'2','j':'25'}
    for g in ({'i':'5','j':'52'},{'i':'2','j':'52'}):
        native,joint,rm,names=build_native(tile_parameters(h,g))
        inner=build_inner(tile_parameters(h,g))
        assert sum(joint.readout)==Q(29,2) and sum(rm)==Q(23,2)
        assert sum(native.transitions['S'][0].values())==Q(29,30)
        assert all(sum(row.values())==Q(1,30) for row in native.transitions['S'][1:])
        for a,rows in native.transitions.items():
            assert len(rows)==24
            assert all(all(p>=0 for p in row.values()) and sum(row.values())<=1 for row in rows)
            if a not in 'SC':assert all(sum(row.get(j,0) for row in rows)==Q(1,24) for j in range(24))
        for w in ('','i','ij','ji','ABij','jAiB','AABiijBB','AAABBBjii'):
            v=''.join(a for a in w if a in h)
            hs=''.join(h[a] for a in v);gs=''.join(g[a] for a in v)
            p,q=fraction(hs),fraction(gs)+Q(1,8**len(gs))
            s,t=[Q(1,2)**w.count(a) for a in 'AB'];x,y=s*s,t*t
            c=(x-s*t+y+(p-q)**2)/16;F=(x*x+c*x*y+y*y)/4
            col=likelihoods(native,'S'+w+'C')
            assert col[0]/sum(col)==F
            col=likelihoods(native,'S'+w)
            u=sum(joint.column(w[::-1]));vminus=sum(Machine(joint.initial,joint.transitions,rm).column(w[::-1]))
            G=u/(u+vminus)
            assert col[0]/sum(col)==G and u+vminus==13*(x+y)
            Ufrac=sum(inner.column(w[::-1])[:6])
            assert G==(x*x+y*y+x*y*(Ufrac+1-s*t+x+y))/13
            assert sum(likelihoods(native,w))==24*Q(1,24)**len(w)
            assert sum(likelihoods(native,w+'C'))==Q(1,24)**len(w)
            before=likelihoods(native,'S'+w);after=likelihoods(native,'S'+w+'SijC')
            assert [p/sum(before) for p in before]==[p/sum(after) for p in after]
            prefix='Aj'
            mu=[p*24**len(prefix)/23 for p in likelihoods(native,prefix,[Q(0)]+[Q(1)]*23)]
            assert sum(mu)==1 and mu[0]>0
            for suffix,prob in ((w,G),(w+'C',F),(w+'SijC',G)):
                actual=likelihoods(native,prefix+'S'+suffix);total=sum(actual)
                expected=[(prob if i==0 else 0)+(1-prob)*mu[i] for i in range(24)]
                assert [p/total for p in actual]==expected
        for w in ('CC','CSC','SCC','CSCCSC','CSASBiC','SSSS','SiS','SASBCS'):
            assert sum(likelihoods(native,w))>0
    print('24-state exact checks passed for both correspondence cases.')


if __name__=='__main__':smoke_check()
