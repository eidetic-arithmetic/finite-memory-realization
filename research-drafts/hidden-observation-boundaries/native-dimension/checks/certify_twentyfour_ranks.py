"""Exact rank certificates for the joint core and the 24-label experiment.

The augmented joint likelihood series (1,P+,P-) has signed dimension 22.
The vectors of full native posteriors nevertheless span all 24 label
coordinates on a legal input.  Thus a fixed categorical lift from fewer than
24 quotient labels cannot preserve this particular full disclosure problem.
Neither assertion is a global native undecidability lower bound.
"""
from fractions import Fraction as Q
from pathlib import Path
import hashlib,json
import certify_symmetry_quotient as c
import native_24_receiver as n
from certify_inner_positive_minimum import PRIME,residue,add_basis,times_row,times_col

H={'i':'225','j':'5522'}
G={'i':'52','j':'252'}


def dense_mod(matrices):
    size=len(next(iter(matrices.values())))
    return {a:[[residue(row.get(j,Q(0))) for j in range(size)] for row in rows]
            for a,rows in matrices.items()}


def reachable(T,initial):
    basis=[];assert add_basis(initial,basis);out=[('',initial)];i=0
    while i<len(out):
        w,v=out[i];i+=1
        for a,M in T.items():
            z=times_row(v,M)
            if add_basis(z,basis):out.append((w+a,z))
    return out


def observable(T,outputs):
    basis=[];out=[]
    for name,v in outputs:
        if add_basis(v,basis):out.append((name,'',v))
    i=0
    while i<len(out):
        name,w,v=out[i];i+=1
        for a,M in T.items():
            z=times_col(M,v)
            if add_basis(z,basis):out.append((name,a+w,z))
    return out


def pivots_det(matrix):
    a=[row[:] for row in matrix];rank=0;cols=[];det=1
    for j in range(len(a[0])):
        p=next((i for i in range(rank,len(a)) if a[i][j]),None)
        if p is None:continue
        if p!=rank:a[p],a[rank]=a[rank],a[p];det=-det
        v=a[rank][j];det=det*v%PRIME;inv=pow(v,-1,PRIME)
        a[rank]=[x*inv%PRIME for x in a[rank]]
        for i in range(rank+1,len(a)):
            x=a[i][j]
            if x:a[i]=[(u-x*v)%PRIME for u,v in zip(a[i],a[rank])]
        cols.append(j);rank+=1
        if rank==len(a):break
    return cols,det%PRIME


def main():
    formal,_,_=n.build_joint({'t':tuple(c.Poly.variable(i) for i in range(4))})
    constraints=[]
    for group in range(2):
        base=1+11*group
        d=[Q(0)]*24
        for i in range(6):d[base+2+i]=Q(1)
        d[base+8]=d[base+10]=Q(-2)
        constraints.append(d)
        assert sum(formal.initial.get(i,Q(0))*d[i] for i in range(24))==0
        for a,rows in formal.transitions.items():
            rx=Q(1,4) if a=='A' else Q(1)
            ry=Q(1,4) if a=='B' else Q(1)
            rho=rx if group==0 else ry;gamma=rho*rx*ry
            assert all(sum((c.Poly.of(p)*d[j] for j,p in row.items()),c.ZERO)==c.Poly.of(gamma*d[i])
                       for i,row in enumerate(rows))
    native,joint,rm,_=n.build_native(n.tile_parameters(H,G))
    T=dense_mod(joint.transitions)
    initial=[residue(joint.initial.get(i,Q(0))) for i in range(24)]
    rows=reachable(T,initial);assert len(rows)==22
    outputs=[('+',list(map(residue,joint.readout))),('-',list(map(residue,rm))),('1',[1]*24)]
    cols=observable(T,outputs)
    h=[[sum(x*y for x,y in zip(row,col))%PRIME for _,_,col in cols] for _,row in rows]
    selected,det=pivots_det(h);assert len(selected)==22 and det
    minor=[[row[j] for j in selected] for row in h]
    assert pivots_det(minor)==(list(range(22)),det)
    nativeT=dense_mod(native.transitions)
    nativecols=observable(nativeT,[('1',[1]*24)])
    assert len(nativecols)==24
    native_minor=[v for _,_,v in nativecols]
    native_pivots,native_det=pivots_det(native_minor)
    assert native_pivots==list(range(24)) and native_det
    report={
        'tiles_h':H,'tiles_g':G,'prime':PRIME,
        'augmented_joint_signed_rank':22,
        'joint_upper_bound_constraints':[[str(x) for x in d] for d in constraints],
        'joint_constraints_preserved_symbolically':True,
        'joint_hankel_minor':{'prefixes':[w for w,_ in rows],
            'suffixes_and_output':[[cols[j][1],cols[j][0]] for j in selected],
            'entries_mod_prime':minor,'determinant_mod_prime':det},
        'native_likelihood_column_dimension':24,
        'native_column_minor':{'words':[w for _,w,_ in nativecols],
            'likelihood_columns_as_rows_mod_prime':native_minor,
            'determinant_mod_prime':native_det},
        'native_posterior_vector_span_dimension':24,
        'interpretation_joint':'Any stochastic simultaneous realization of these same P+,P- functions needs at least 22 states, since its constant-one output comes for free.',
        'interpretation_native':'A fixed linear categorical lift from a quotient posterior with fewer than 24 coordinates cannot reproduce all original-label posterior vectors of this native experiment.',
        'limitation':'Neither statement rules out a redesigned smaller native undecidability reduction.',
        'native_builder_sha256':hashlib.sha256(Path(n.__file__).read_bytes()).hexdigest()}
    output=json.dumps(report,sort_keys=True,indent=2)+'\n'
    path=Path(__file__).with_name('twentyfour_rank_certificate.json');path.write_text(output)
    print(json.dumps({k:report[k] for k in ('augmented_joint_signed_rank',
        'native_likelihood_column_dimension','native_posterior_vector_span_dimension')},indent=2))
    print('joint_minor_det_mod_prime:',det)
    print('native_minor_det_mod_prime:',native_det)
    print('certificate_sha256:',hashlib.sha256(output.encode()).hexdigest())
    print('certificate:',path)


if __name__=='__main__':main()
