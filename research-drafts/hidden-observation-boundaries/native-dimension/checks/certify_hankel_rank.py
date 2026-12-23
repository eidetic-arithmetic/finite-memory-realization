"""Exact 22/24-dimensional signed-rank certificates for the likelihood machines.

The upper bounds are certified over four symbolic tile parameters.  Lower bounds
are nonzero minors over a prime field at a legal, explicitly specified pair of
base-eight tile encodings.  Since all rational denominators are powers of two,
the nonzero residues prove nonzero rational determinants without huge integers.
Only the standard library and the companion script are required.
"""
from fractions import Fraction as Q
from math import comb,isqrt
from pathlib import Path
import hashlib,json
import certify_symmetry_quotient as core


VARIABLES=['s','t','x','y','e','p','q']
EXP0=(0,)*len(VARIABLES)


def obs_const(c):
    return {EXP0:Q(c)} if c else {}


def obs_var(name):
    return {tuple(int(v==name) for v in VARIABLES):Q(1)}


def obs_add(f,g):
    out=f.copy()
    for e,c in g.items():
        out[e]=out.get(e,Q(0))+c
        if not out[e]:del out[e]
    return out


def obs_mul(f,g):
    out={}
    for e,c in f.items():
        for ee,cc in g.items():
            k=tuple(a+b for a,b in zip(e,ee))
            out[k]=out.get(k,Q(0))+c*cc
            if not out[k]:del out[k]
    return out


def install_observations():
    old={name:getattr(core,name) for name in
         ('constant','clock','fraction','independent','mix','complement')}
    def constant(prob):
        m=old['constant'](prob);m.obs=[obs_const(prob)];return m
    def clock(kind,letters):
        m=old['clock'](kind,letters);m.obs=[obs_var(kind),{}];return m
    def fraction(kind,index):
        m=old['fraction'](kind,index);m.obs=[obs_var(kind),obs_const(1),{}];return m
    def independent(l,r):
        m=old['independent'](l,r)
        m.obs=[obs_mul(f,g) for f in l.obs for g in r.obs];return m
    def mix(parts):
        m=old['mix'](parts);m.obs=[f for _,p in parts for f in p.obs];return m
    def complement(oldm):
        m=old['complement'](oldm)
        m.obs=[obs_add(obs_const(1),{e:-c for e,c in f.items()}) for f in oldm.obs]
        return m
    for name,func in locals().copy().items():
        if name in old:setattr(core,name,func)


def ppow(p,k):
    ans=core.ONE
    for _ in range(k):ans=ans*p
    return ans


def poly_obs_add(target,e,c):
    target[e]=target.get(e,core.ZERO)+c
    if not target[e]:del target[e]


def prefix_substitute(f,letter):
    out={}
    dh,zh,dg,zg=[core.Poly.variable(i) for i in range(4)]
    for e,c in f.items():
        if letter!='t':
            idx={'a':0,'b':1,'A':2,'B':3}[letter]
            poly_obs_add(out,e,core.Poly.of(c*Q(1,2)**e[idx]))
        else:
            for i in range(e[5]+1):
                for j in range(e[6]+1):
                    ee=e[:5]+(i,j)
                    coeff=core.Poly.of(c*Q(1,2)**e[4]*comb(e[5],i)*comb(e[6],j))
                    coeff=coeff*ppow(dh,i)*ppow(zh,e[5]-i)*ppow(dg,j)*ppow(zg,e[6]-j)
                    poly_obs_add(out,ee,coeff)
    return out


def check_observations(machine):
    for i,f in enumerate(machine.obs):
        # Empty word: s=t=x=y=e=1 and p=q=0.
        assert sum(c for e,c in f.items() if not(e[5] or e[6])) == machine.readout[i]
        for a in core.ALPHABET:
            expected=prefix_substitute(f,a)
            actual={}
            for j,p in machine.transitions[a][i].items():
                for e,c in machine.obs[j].items():poly_obs_add(actual,e,p*c)
            assert actual==expected


PRIME=1000003


def residue(q):
    q=Q(q)
    assert q.denominator%PRIME
    return q.numerator%PRIME*pow(q.denominator,-1,PRIME)%PRIME


def digits(s):
    return sum((Q(int(c),8**k) for k,c in enumerate(s,1)),Q(0))


TILES={'i':['225','52'],'j':['5522','252']}


def instantiate(machine):
    trans={a:[{j:residue(p.evaluate((0,0,0,0))) for j,p in row.items()}
              for row in machine.transitions[a]] for a in 'abAB'}
    for a,(h,g) in TILES.items():
        val=(Q(1,8**len(h)),digits(h),Q(1,8**len(g)),digits(g))
        trans[a]=[{j:residue(p.evaluate(val)) for j,p in row.items()}
                  for row in machine.transitions['t']]
    return trans


def row_times(row,mat):
    out=[0]*len(row)
    for i,c in enumerate(row):
        if c:
            for j,p in mat[i].items():out[j]=(out[j]+c*p)%PRIME
    return out


def times_col(mat,col):
    return [sum(p*col[j] for j,p in row.items())%PRIME for row in mat]


def add_basis(vec,basis):
    x=vec[:]
    for pivot,b in basis:
        c=x[pivot]
        if c:x=[(v-c*w)%PRIME for v,w in zip(x,b)]
    p=next((i for i,v in enumerate(x) if v),None)
    if p is None:return False
    inv=pow(x[p],-1,PRIME)
    x=[v*inv%PRIME for v in x]
    basis.append((p,x));basis.sort(key=lambda t:t[0]);return True


def reachable(trans,initials):
    basis=[];kept=[];queue=[]
    for label,row in initials:
        if add_basis(row,basis):kept.append((label,'',row));queue.append((label,'',row))
    cursor=0
    while cursor<len(queue):
        label,w,row=queue[cursor];cursor+=1
        for a,mat in trans.items():
            new=row_times(row,mat)
            if add_basis(new,basis):
                kept.append((label,w+a,new));queue.append((label,w+a,new))
    return kept


def observable(trans,readout):
    basis=[];kept=[];queue=[]
    assert add_basis(readout,basis)
    kept.append(('',readout));queue.append(('',readout));cursor=0
    while cursor<len(queue):
        w,col=queue[cursor];cursor+=1
        for a,mat in trans.items():
            new=times_col(mat,col)
            if add_basis(new,basis):kept.append((a+w,new));queue.append((a+w,new))
    return kept


def pivot_cols_and_det(matrix):
    a=[row[:] for row in matrix]
    pivotcols=[];det=1;k=0
    for j in range(len(a[0])):
        p=next((i for i in range(k,len(a)) if a[i][j]),None)
        if p is None:continue
        if p!=k:a[k],a[p]=a[p],a[k];det=-det
        v=a[k][j];det=det*v%PRIME
        inv=pow(v,-1,PRIME);a[k]=[v*inv%PRIME for v in a[k]]
        for i in range(k+1,len(a)):
            c=a[i][j]
            if c:a[i]=[(v-c*w)%PRIME for v,w in zip(a[i],a[k])]
        pivotcols.append(j);k+=1
        if k==len(a):break
    return pivotcols,det%PRIME


def lower_certificate(machine,initials,expected):
    trans=instantiate(machine)
    rows=reachable(trans,initials)
    cols=observable(trans,list(map(residue,machine.readout)))
    h=[[sum(u*v for u,v in zip(row,col))%PRIME for _,col in cols]
       for _,_,row in rows]
    # Choose independent rows of the actual pairing, not just system rows.
    hb=[];ri=[]
    for i,row in enumerate(h):
        if add_basis(row,hb):ri.append(i)
    reduced=[h[i] for i in ri]
    ci,det=pivot_cols_and_det(reduced)
    assert len(ri)==len(ci)==expected and det
    minor=[[h[i][j] for j in ci] for i in ri]
    assert pivot_cols_and_det(minor)==(list(range(expected)),det)
    return {'rank':expected,'prime':PRIME,'minor_det_mod_prime':det,
            'prefixes':[[rows[i][0],rows[i][1]] for i in ri],
            'suffixes':[cols[j][0] for j in ci],
            'hankel_minor_mod_prime':minor,
            'reachable_dimension_mod_prime':len(rows),
            'observable_dimension_mod_prime':len(cols)}


def main():
    assert all(PRIME%d for d in range(2,isqrt(PRIME)+1))
    install_observations()
    plus,minus=core.gadgets()
    pair=core.mix([(Q(1,2),plus),(Q(1,2),minus)])
    check_observations(pair)
    part,trace=core.bisimulation(pair)
    q=core.quotient(pair,part)
    blocks=core.classes(part)
    for block in blocks:
        assert all(pair.obs[i]==pair.obs[block[0]] for i in block)
    basis=sorted({e for f in pair.obs for e in f})
    plusbasis=sorted({e for f in plus.obs for e in f})
    assert len(plusbasis)==22 and len(basis)==24
    initials=[]
    for label,offset,m in (('+',0,plus),('-',708,minus)):
        row=[0]*len(q.readout)
        for i,p in m.initial.items():row[part[offset+i]]=(row[part[offset+i]]+residue(p))%PRIME
        initials.append((label,row))
    pluscert=lower_certificate(q,initials[:1],22)
    commoncert=lower_certificate(q,initials,24)
    report={'variables':VARIABLES,'legal_tiles':TILES,
            'upper_bound_check':'For every source state i and letter a, g_i(a w)=sum_j T_a[i,j] g_j(w), checked as rational polynomial identity.',
            'plus_monomials':[list(e) for e in plusbasis],
            'common_monomials':[list(e) for e in basis],
            'plus':pluscert,'common':commoncert,
            'meaning':'22 and 24 are exact signed Hankel ranks for these legal parameters; 24 is a lower bound for any common ordinary stochastic realization of the unchanged pair P+,P-. It is not a lower bound for all undecidable native plants.'}
    data=json.dumps(report,sort_keys=True,indent=2)+'\n'
    path=Path(__file__).with_name('hankel_rank_certificate.json');path.write_text(data)
    print(json.dumps({'plus_rank':22,'common_rank':24,
                      'plus_minor_mod_prime':pluscert['minor_det_mod_prime'],
                      'common_minor_mod_prime':commoncert['minor_det_mod_prime'],
                      'prime':PRIME},indent=2))
    print('certificate_sha256:',hashlib.sha256(data.encode()).hexdigest())
    print('certificate:',path)


if __name__=='__main__':main()
