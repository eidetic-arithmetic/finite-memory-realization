"""Certify signed dimension 9 and minimum stochastic dimension 10 for H.

The final lower bound uses the elementary fixed-row lemma stated in the
companion proof note.  This file verifies its finite exact linear-algebra
premises, including a nonzero Hankel minor and all invariant-space dimensions.
Only Python's standard library is used.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import hashlib,json
from native_50_receiver import build_inner,tile_parameters

PRIME=1000003
H={'i':'225','j':'5522'}
G={'i':'52','j':'252'}


def exact_rank(rows):
    a=[list(map(Q,row)) for row in rows];rank=0;pivots=[]
    for j in range(len(a[0])):
        p=next((i for i in range(rank,len(a)) if a[i][j]),None)
        if p is None:continue
        a[rank],a[p]=a[p],a[rank];v=a[rank][j]
        a[rank]=[x/v for x in a[rank]]
        for i in range(rank+1,len(a)):
            v=a[i][j]
            if v:a[i]=[x-v*y for x,y in zip(a[i],a[rank])]
        pivots.append(j);rank+=1
        if rank==len(a):break
    return rank,pivots


def residue(v):
    v=Q(v);assert v.denominator%PRIME
    return v.numerator%PRIME*pow(v.denominator,-1,PRIME)%PRIME


def add_basis(v,basis):
    v=v[:]
    for p,row in basis:
        if v[p]:
            x=v[p];v=[(a-x*b)%PRIME for a,b in zip(v,row)]
    p=next((i for i,x in enumerate(v) if x),None)
    if p is None:return False
    inv=pow(v[p],-1,PRIME);basis.append((p,[x*inv%PRIME for x in v]));basis.sort()
    return True


def times_row(v,M):
    return [sum(v[i]*M[i][j] for i in range(len(v)))%PRIME for j in range(len(v))]


def times_col(M,v):
    return [sum(x*y for x,y in zip(row,v))%PRIME for row in M]


def hankel_certificate(matrices,initial,readout):
    T={a:[[residue(x) for x in row] for row in M] for a,M in matrices.items()}
    rows=[];basis=[];v=list(map(residue,initial));assert add_basis(v,basis);rows=[('',v)]
    cursor=0
    while cursor<len(rows):
        w,v=rows[cursor];cursor+=1
        for a,M in T.items():
            new=times_row(v,M)
            if add_basis(new,basis):rows.append((w+a,new))
    cols=[];basis=[];v=list(map(residue,readout));assert add_basis(v,basis);cols=[('',v)]
    cursor=0
    while cursor<len(cols):
        w,v=cols[cursor];cursor+=1
        for a,M in T.items():
            new=times_col(M,v)
            if add_basis(new,basis):cols.append((a+w,new))
    assert len(rows)==len(cols)==9
    mat=[[sum(x*y for x,y in zip(row,col))%PRIME for _,col in cols] for _,row in rows]
    work=[row[:] for row in mat];det=1
    for j in range(9):
        p=next((i for i in range(j,9) if work[i][j]),None);assert p is not None
        if p!=j:work[p],work[j]=work[j],work[p];det=-det
        v=work[j][j];det=det*v%PRIME;inv=pow(v,-1,PRIME)
        work[j]=[x*inv%PRIME for x in work[j]]
        for i in range(j+1,9):
            x=work[i][j]
            if x:work[i]=[(a-x*b)%PRIME for a,b in zip(work[i],work[j])]
    assert det
    return {'prime':PRIME,'prefixes':[w for w,_ in rows],'suffixes':[w for w,_ in cols],
            'minor_mod_prime':mat,'determinant_mod_prime':det,'rank':9}


def main():
    assert all(PRIME%d for d in range(2,isqrt(PRIME)+1))
    machine=build_inner(tile_parameters(H,G))
    full={a:[[row.get(j,Q(0)) for j in range(10)] for row in rows]
          for a,rows in machine.transitions.items()}
    initial=[machine.initial.get(i,Q(0)) for i in range(10)]
    d=[Q(1)]*6+[Q(-1)]*4
    assert sum(initial[i]*d[i] for i in range(10))==0
    # Basis b_i=e_i+d_i*e_9 of the reachable hyperplane d-perp.
    basis=[[Q(int(i==j))+(d[i] if j==9 else 0) for j in range(10)] for i in range(9)]
    reduced={a:[row[:9] for row in M[:9]] for a,M in full.items()}
    for a,M in full.items():
        assert all(sum(M[i][j]*d[j] for j in range(10))==d[i] for i in range(10))
        # Verify B*T=M_reduced*B exactly.
        left=[[sum(basis[i][k]*M[k][j] for k in range(10)) for j in range(10)] for i in range(9)]
        right=[[sum(reduced[a][i][k]*basis[k][j] for k in range(9)) for j in range(10)] for i in range(9)]
        assert left==right
    initial9=initial[:9]
    assert [sum(initial9[i]*basis[i][j] for i in range(9)) for j in range(10)]==initial
    readout9=[sum(basis[i][j]*machine.readout[j] for j in range(10)) for i in range(9)]
    mass=[Q(2)]*6+[Q(0)]*3
    assert sum(initial9[i]*mass[i] for i in range(9))==1
    for M in reduced.values():
        assert all(sum(row[j]*mass[j] for j in range(9))==mass[i] for i,row in enumerate(M))
    # Common right-fixed functionals for all letters: dimension one.
    right_constraints=[[M[i][j]-int(i==j) for j in range(9)]
                       for M in reduced.values() for i in range(9)]
    right_rank,right_pivots=exact_rank(right_constraints)
    assert right_rank==8
    # Common left-fixed rows for the two tile matrices: dimension three,
    # exactly the last three coordinate directions; all have zero mass.
    left_constraints=[[reduced[a][j][i]-int(i==j) for j in range(9)]
                      for a in ('i','j') for i in range(9)]
    left_rank,left_pivots=exact_rank(left_constraints)
    assert left_rank==6
    fixed_rows=[]
    for k in range(6,9):
        row=[Q(int(i==k)) for i in range(9)];fixed_rows.append(row)
        assert sum(row[i]*mass[i] for i in range(9))==0
        for a in ('i','j'):
            assert [sum(row[i]*reduced[a][i][j] for i in range(9)) for j in range(9)]==row
    hankel=hankel_certificate(reduced,initial9,readout9)
    assert all(all(p>=0 for p in row.values()) and sum(row.values())==1
               for rows in machine.transitions.values() for row in rows)
    assert all(0<=r<=1 for r in machine.readout)
    report={
        'tiles_h':H,'tiles_g':G,'signed_dimension':9,'minimum_stochastic_dimension':10,
        'ten_state_stochastic_realization_verified':True,
        'nine_dimensional_intertwining_verified':True,
        'reachable_hyperplane_normal':[str(v) for v in d],
        'nine_dimensional_initial':[str(v) for v in initial9],
        'nine_dimensional_readout':[str(v) for v in readout9],
        'unique_normalized_common_mass_functional':[str(v) for v in mass],
        'global_common_right_fixed_dimension':1,
        'global_common_right_constraint_pivots':right_pivots,
        'tile_common_left_fixed_dimension':3,
        'tile_common_left_constraint_pivots':left_pivots,
        'tile_common_left_fixed_basis':[[str(v) for v in row] for row in fixed_rows],
        'all_tile_common_fixed_rows_have_zero_mass':True,
        'hankel_minor':hankel,
        'proof_dependency':'For stochastic matrices, positive and negative parts of a common fixed signed row are separately fixed. Minimal-realization similarity must carry the unique normalized mass functional to the all-ones functional. The certified nonzero zero-mass common fixed space therefore excludes every 9-state stochastic realization.',
        'scope':'Exact minimum for this shifted inner acceptance series on the displayed legal input; no global native-dimension lower bound is asserted.'}
    output=json.dumps(report,sort_keys=True,indent=2)+'\n'
    path=Path(__file__).with_name('inner_positive_minimum_certificate.json');path.write_text(output)
    print(json.dumps({k:report[k] for k in ('signed_dimension','minimum_stochastic_dimension',
        'global_common_right_fixed_dimension','tile_common_left_fixed_dimension','all_tile_common_fixed_rows_have_zero_mass')},indent=2))
    print('hankel_minor_det_mod_prime:',hankel['determinant_mod_prime'])
    print('certificate_sha256:',hashlib.sha256(output.encode()).hexdigest())
    print('certificate:',path)


if __name__=='__main__':main()
