"""25-state native receiver construction by transposing a two-output core.

Uses build_inner and tile_parameters from the prior native_50_receiver.py.
All arithmetic is exact. The ordinary native matrices are scaled transposes,
and thus are substochastic with uniform prior a common left eigenvector.
"""
from fractions import Fraction as Q
from native_50_receiver import Machine,build_inner,tile_parameters,fraction,addto


def build_joint(parameters):
    inner=build_inner(parameters)
    # zero; for each z: Z=(0,z), C=(z^3,z-z^3), H_i=(g_z u_i,z-g_z u_i).
    tr={};names=['zero'];rp=[Q(0)];rm=[Q(0)];nu={}
    for group,z in enumerate(('x','y')):
        base=1+12*group
        names += [z+':Z',z+':C']+[z+':H:'+str(i) for i in range(10)]
        rp += [Q(0),Q(1)]+inner.readout
        rm += [Q(1),Q(0)]+[1-r for r in inner.readout]
        nu[base]=Q(1,8);nu[base+1]=Q(1,8)
        for i,p in inner.initial.items():nu[base+2+i]=p/4
    assert len(rp)==25 and sum(nu.values())==1
    for a,H in inner.transitions.items():
        rx=Q(1,2) if a=='A' else Q(1)
        ry=Q(1,2) if a=='B' else Q(1)
        rows=[{0:Q(1)}]
        for group in range(2):
            base=1+12*group;rho=rx if group==0 else ry;gamma=rho*rx*ry
            rows += [{base:rho,0:1-rho},
                     {base+1:rho**3,base:rho-rho**3,0:1-rho}]
            for i in range(10):
                row={base:rho-gamma,0:1-rho}
                for j,p in H[i].items():addto(row,base+2+j,gamma*p)
                rows.append(row)
        tr[a]=[{j:p for j,p in row.items() if p} for row in rows]
    return Machine(nu,tr,rp),rm,names


def build_native(parameters):
    joint,rm,names=build_joint(parameters)
    rp=joint.readout
    tr={}
    for a,rows in joint.transitions.items():
        out=[{} for _ in range(25)]
        for i,row in enumerate(rows):
            for j,p in row.items():out[j][i]=p*Q(1,25)
        tr[a]=out
    S=[{j:p/14 for j,p in enumerate(rp) if p}]
    S += [{j:p/(24*14) for j,p in enumerate(rm) if p} for _ in range(24)]
    tr['S']=S
    readout=[joint.initial.get(i,Q(0)) for i in range(25)]
    tr['C']=[{2:r} if r else {} for r in readout]
    return Machine({i:Q(1,25) for i in range(25)},tr,readout),joint,rm,names


def likelihoods(machine,word,terminal=None):
    col=list(terminal) if terminal is not None else [Q(1)]*len(machine.readout)
    for a in reversed(word):
        col=[sum(p*col[j] for j,p in row.items()) for row in machine.transitions[a]]
    return col


def smoke_check():
    h={'i':'2','j':'25'}
    for g in ({'i':'5','j':'52'},{'i':'2','j':'52'}):
        native,joint,rm,names=build_native(tile_parameters(h,g))
        assert sum(joint.readout)==Q(53,4) and sum(rm)==Q(43,4)
        for a,rows in native.transitions.items():
            assert len(rows)==25
            assert all(all(p>=0 for p in row.values()) and sum(row.values())<=1 for row in rows)
            if a not in 'SC':assert all(sum(row.get(j,0) for row in rows)==Q(1,25) for j in range(25))
        for w in ('','i','ij','ji','ABabij','jAiB','AAbiijBBa'):
            v=''.join(a for a in w if a in h)
            hs=''.join(h[a] for a in v);gs=''.join(g[a] for a in v)
            p,q=fraction(hs),fraction(gs)+Q(1,8**len(gs))
            s,t,x,y=[Q(1,2)**w.count(a) for a in 'abAB']
            c=(s*s-s*t+t*t+(p-q)**2)/16;F=(x*x+c*x*y+y*y)/4
            col=likelihoods(native,'S'+w+'C')
            assert col[0]/sum(col)==F
            col=likelihoods(native,'S'+w)
            u=sum(joint.column(w[::-1]))
            vminus=sum(Machine(joint.initial,joint.transitions,rm).column(w[::-1]))
            G=u/(u+vminus)
            assert col[0]/sum(col)==G
            assert u+vminus==12*(x+y)
            assert sum(likelihoods(native,w))==25*Q(1,25)**len(w)
            assert sum(likelihoods(native,w+'C'))==Q(1,25)**len(w)
            before=likelihoods(native,'S'+w)
            after=likelihoods(native,'S'+w+'SijC')
            assert [p/sum(before) for p in before]==[p/sum(after) for p in after]
            prefix='Aj'
            mu=[p*25**len(prefix)/24 for p in likelihoods(native,prefix,[Q(0)]+[Q(1)]*24)]
            assert sum(mu)==1 and mu[0]>0
            for suffix,prob in ((w,G),(w+'C',F),(w+'SijC',G)):
                actual=likelihoods(native,prefix+'S'+suffix);total=sum(actual)
                expected=[(prob if i==0 else 0)+(1-prob)*mu[i] for i in range(25)]
                assert [p/total for p in actual]==expected
        for w in ('CC','CSC','SCC','CSCCSC','CSASBiC','SSSS','SiS','SASBCS'):
            assert sum(likelihoods(native,w))>0
    print('25-state exact checks passed for both correspondence cases.')


if __name__=='__main__':smoke_check()
