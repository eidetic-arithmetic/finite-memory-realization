"""Exact 50-state native plant for finite-receiver undecidability.

Standard-library implementation. build_native accepts one four-tuple
(dh,zh,dg,zg) per tile; entries can be rational numbers or formal polynomials.
The tuple is (8^-len(h), frac(h), 8^-len(g), frac(g)).
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations_with_replacement


@dataclass
class Machine:
    initial: dict
    transitions: dict
    readout: list

    def column(self, word):
        col=self.readout
        for a in reversed(word):
            col=[sum(p*col[j] for j,p in row.items())
                 for row in self.transitions[a]]
        return col

    def probability(self, word):
        col=self.column(word)
        return sum(p*col[j] for j,p in self.initial.items())


def addto(row, j, p):
    row[j]=row.get(j,0)+p
    if not row[j]:del row[j]


def fraction(digits):
    return sum((Q(int(d),8**k) for k,d in enumerate(digits,1)),Q(0))


def tile_parameters(h,g):
    assert set(h)==set(g)
    assert all(word and set(word)<=set('25') for word in list(h.values())+list(g.values()))
    assert not set(h)&set('abABSC')
    return {a:(Q(1,8**len(h[a])),fraction(h[a]),Q(1,8**len(g[a])),fraction(g[a])) for a in h}


def build_inner(parameters):
    """Ten-state sampler for (1+c)/2; c=(s²-st+t²+(p-q)²)/16."""
    alphabet=list('abAB')+list(parameters)
    pairs=list(combinations_with_replacement(range(3),2))
    pair_index={ij:k for k,ij in enumerate(pairs)}
    tr={}
    for a in alphabet:
        if a in parameters:
            dh,zh,dg,zg=parameters[a]
            affine=[]
            for p,q in ((0,0),(2,0),(0,2)):
                u=(zh+dh*p)*Q(1,2);v=(zg+dg*q)*Q(1,2)
                affine.append({0:1-u-v,1:u,2:v})
        else:affine=[{i:Q(1)} for i in range(3)]
        rows=[]
        for i,j in pairs:
            row={}
            for k,u in affine[i].items():
                for l,v in affine[j].items():
                    addto(row,pair_index[tuple(sorted((k,l)))],u*v)
            rows.append(row)
        # Shifted clock quadratic. These four states form a closed block.
        for i,controls,rho in ((6,'a',Q(1,4)),(7,'b',Q(1,4)),(8,'ab',Q(1,2))):
            rows.append({i:rho,9:1-rho} if a in controls else {i:Q(1)})
        rows.append({9:Q(1)})
        tr[a]=rows
    observable=[0,2,-2]
    readout=[Q(1,2)+Q(observable[i]*observable[j],16) for i,j in pairs]
    readout += [Q(3,4),Q(3,4),Q(3,8),Q(1,2)]
    initial={0:Q(1,8),2:Q(1,4),5:Q(1,8),6:Q(1,8),7:Q(1,8),8:Q(1,4)}
    return Machine(initial,tr,readout)


def build_core(parameters):
    """Common 47-state positive realization of P+ and P-."""
    inner=build_inner(parameters)
    names=['zero']
    for z in ('x','y'):
        names += [z+'^3',z+'-'+z+'^3',z]
        names += [z+':plus:'+str(i) for i in range(10)]
        names += [z+':minus:'+str(i) for i in range(10)]
    assert len(names)==47
    rows_by_letter={}
    readout=[Q(0)]
    for z in ('x','y'):readout += [Q(1),Q(0),Q(1)]+inner.readout+[1-r for r in inner.readout]
    for a,T in inner.transitions.items():
        rows=[{0:Q(1)}]
        rx=Q(1,2) if a=='A' else Q(1)
        ry=Q(1,2) if a=='B' else Q(1)
        for group,z in enumerate(('x','y')):
            base=1+23*group;cube,difference,gate=base,base+1,base+2
            rho=rx if z=='x' else ry;gamma=rho*rx*ry
            rows.append({cube:rho**3,0:1-rho**3})
            rows.append({difference:rho**3,gate:rho-rho**3,0:1-rho})
            rows.append({gate:rho,0:1-rho})
            for i in range(10):
                row={0:1-gamma}
                for j,p in T[i].items():addto(row,base+3+j,gamma*p)
                rows.append(row)
            for i in range(10):
                row={gate:rho-gamma,0:1-rho}
                for j,p in T[i].items():addto(row,base+13+j,gamma*p)
                rows.append(row)
        rows_by_letter[a]=[{j:p for j,p in row.items() if p} for row in rows]
    alpha_plus={0:Q(1,4)};alpha_minus={}
    for group in range(2):
        base=1+23*group
        alpha_plus[base]=Q(1,8)
        alpha_minus[base+1]=Q(1,8);alpha_minus[base+2]=Q(1,8)
        for i,p in inner.initial.items():
            alpha_plus[base+3+i]=p/4
            alpha_minus[base+13+i]=p/4
    assert sum(alpha_plus.values())==sum(alpha_minus.values())==1
    return Machine(alpha_plus,rows_by_letter,readout),alpha_plus,alpha_minus,names


def build_native(parameters):
    core,alpha_plus,alpha_minus,names=build_core(parameters)
    bx,by,h=47,48,49
    tr={}
    for a,rows in core.transitions.items():
        tr[a]=rows+[
            {bx:Q(1,2),h:Q(1,2)} if a=='A' else {bx:Q(1)},
            {by:Q(1,2),h:Q(1,2)} if a=='B' else {by:Q(1)},
            {h:Q(1)}]
    readout=[r/12 for r in core.readout]+[Q(0),Q(0),Q(1)]
    tr['S']=[{j:p/47 for j,p in alpha_minus.items()} for _ in range(47)]
    tr['S'] += [{j:p/3 for j,p in alpha_plus.items()} for _ in range(3)]
    tr['C']=[{h:r} if r else {} for r in readout]
    native=Machine({i:Q(1,50) for i in range(50)},tr,readout)
    return native,core,alpha_plus,alpha_minus,names+['1-x','1-y','one']


def likelihoods(native,word):
    col=[Q(1)]*50
    for a in reversed(word):
        col=[sum(p*col[j] for j,p in row.items()) for row in native.transitions[a]]
    return col


def smoke_check():
    h={'i':'2','j':'25'}
    for g in ({'i':'5','j':'52'},{'i':'2','j':'52'}):
        native,core,ap,am,names=build_native(tile_parameters(h,g))
        for letter,rows in native.transitions.items():
            assert len(rows)==50
            for row in rows:
                assert all(p>=0 for p in row.values()) and sum(row.values())<=1
                if letter not in 'SC':assert sum(row.values())==1
        assert len(native.readout)==50 and all(0<=r<=1 for r in native.readout)
        for w in ('','i','ij','ji','ABabij','jAiB','AAbiijBBa'):
            v=''.join(a for a in reversed(w) if a in h)
            hs=''.join(h[a] for a in v);gs=''.join(g[a] for a in v)
            p,q=fraction(hs),fraction(gs)+Q(1,8**len(gs))
            s,t,x,y=[Q(1,2)**w.count(a) for a in 'abAB']
            c=(s*s-s*t+t*t+(p-q)**2)/16;F=(x*x+c*x*y+y*y)/4
            col=likelihoods(native,'S'+w+'C')
            assert sum(col[47:])/sum(col)==F
            assert len(set(col[:47]))==len(set(col[47:]))==1
            assert sum(likelihoods(native,w+'C'))==3
            col2=likelihoods(native,'S'+w+'S'+'jA'+'C')
            assert sum(col2[47:])/sum(col2)==Q(1,2)
        for w in ('CC','CSC','SCC','SSCC','CSCCSC','SSS','CSASBiC'):
            assert sum(likelihoods(native,w))>0
    print('Exact numerical checks passed for both correspondence cases: 50 native states.')


if __name__=='__main__':smoke_check()
