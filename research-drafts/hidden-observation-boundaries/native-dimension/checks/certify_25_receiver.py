"""Universal exact certificate for the 25-state transposed native receiver.

Uses the standard-library polynomial helpers from the preceding certificates.
All native matrices, including S and C, are serialized.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement,product
from pathlib import Path
import hashlib,json
import certify_symmetry_quotient as c
import audit_compact_receiver as a
import native_25_receiver as n
from native_50_receiver import build_inner,Machine
from certify_50_receiver import rational_determinant,power


def observations():
    s,t,x,y,Z,U,V=[a.var(v) for v in a.VARIABLES]
    vals=[Z,a.add(Z,a.scale(U,2)),a.add(Z,a.scale(V,-2))]
    inner=[a.add(a.const(Q(1,2)),a.scale(a.mul(vals[i],vals[j]),Q(1,16)))
           for i,j in combinations_with_replacement(range(3),2)]
    inner += [a.add(a.const(Q(1,2)),a.scale(a.power(s,2),Q(1,4))),
              a.add(a.const(Q(1,2)),a.scale(a.power(t,2),Q(1,4))),
              a.add(a.const(Q(1,2)),a.scale(a.mul(s,t),Q(-1,8))),a.const(Q(1,2))]
    plus=[{}];minus=[{}]
    for z in (x,y):
        gamma=a.mul(a.mul(z,x),y);cube=a.power(z,3)
        plus += [{},cube]+[a.mul(gamma,f) for f in inner]
        minus += [z,a.add(z,a.scale(cube,-1))]+[a.add(z,a.scale(a.mul(gamma,f),-1)) for f in inner]
    return inner,plus,minus


def add_all(fs):
    result={}
    for f in fs:result=a.add(result,f)
    return result


def serialize(machine):
    return {'initial':[[i,str(p)] for i,p in sorted(machine.initial.items())],
            'readout':[str(p) for p in machine.readout],
            'transitions':{letter:[[[j,c.Poly.of(p).as_json()] for j,p in sorted(row.items())]
                                  for row in rows] for letter,rows in machine.transitions.items()}}


def determinants(joint,inner,native):
    dh,zh,dg,zg=[c.Poly.variable(i) for i in range(4)]
    vertices=((0,0),(2,0),(0,2));B=[]
    for i,j in combinations_with_replacement(range(3),2):
        p,q=vertices[i];pp,qq=vertices[j]
        B.append([Q(1),Q(p+pp,2),Q(q+qq,2),Q(p*pp),Q(p*qq+q*pp,2),Q(q*qq)])
    assert rational_determinant(B)==32
    U=[[c.ZERO for _ in range(6)] for _ in range(6)]
    for i,v in enumerate((c.ONE,dh,dg,dh*dh,dh*dg,dg*dg)):U[i][i]=v
    U[0][1]=zh;U[0][2]=zg;U[0][3]=zh*zh;U[1][3]=2*zh*dh
    U[0][4]=zh*zg;U[1][4]=dh*zg;U[2][4]=zh*dg
    U[0][5]=zg*zg;U[2][5]=2*zg*dg
    for i in range(6):
        for j in range(6):
            assert sum((c.Poly.of(p)*B[k][j] for k,p in inner.transitions['t'][i].items()),c.ZERO)==sum((B[i][k]*U[k][j] for k in range(6)),c.ZERO)
    for letter,rows in inner.transitions.items():
        assert all(all((j<6)==(i<6) for j in row) for i,row in enumerate(rows))
        assert all(all(j>=i for j in rows[i]) for i in range(6,10))
        if letter=='t':assert all(rows[i]=={i:Q(1)} for i in range(6,10))
        else:
            assert all(rows[i]=={i:Q(1)} for i in range(6))
            clock_det=Q(1)
            for i in range(6,10):clock_det*=rows[i].get(i,0)
            assert clock_det==(Q(1,8) if letter in 'ab' else Q(1))
    blocks=[[0],[1],[2],list(range(3,13)),[13],[14],list(range(15,25))]
    bi={i:k for k,block in enumerate(blocks) for i in block};out={}
    for letter in c.ALPHABET:
        rows=joint.transitions[letter]
        assert all(all(bi[j]<=bi[i] for j in row) for i,row in enumerate(rows))
        rx=Q(1,2) if letter=='A' else Q(1);ry=Q(1,2) if letter=='B' else Q(1)
        detH=power(dh*dg,4) if letter=='t' else c.Poly.of(Q(1,8) if letter in 'ab' else 1)
        det=c.ONE
        for block in blocks:
            if len(block)==1:det*=c.Poly.of(rows[block[0]].get(block[0],0))
            else:
                rho=rx if block[0]==3 else ry;gamma=rho*rx*ry
                for i,state in enumerate(block):
                    assert {j-block[0]:p for j,p in rows[state].items() if j in block}=={j:gamma*p for j,p in inner.transitions[letter][i].items()}
                det*=gamma**10*detH
        assert det==(rx*ry)**34*detH*detH
        out[letter]=(det*Q(1,25**25)).as_json()
    return {'moment_change_of_basis_determinant':'32','joint_block_triangular_verified':True,
            'ordinary_native_determinants':out,
            'formula':'25^-25 * (rho_x*rho_y)^34 * det(H_letter)^2'}


def main():
    params={'t':tuple(c.Poly.variable(i) for i in range(4))}
    native,joint,rm,names=n.build_native(params)
    inner=build_inner(params);ifs,pfs,mfs=observations()
    a.verify_semantics(inner,ifs);a.verify_semantics(joint,pfs)
    a.verify_semantics(Machine(joint.initial,joint.transitions,rm),mfs)
    s,t,x,y,Z,U,V=[a.var(v) for v in a.VARIABLES]
    ci=a.scale(a.add(a.add(a.add(a.power(s,2),a.scale(a.mul(s,t),-1)),a.power(t,2)),
                    a.power(a.add(Z,a.scale(V,-1)),2)),Q(1,16))
    pp=a.initial_function(joint.initial,pfs);pm=a.initial_function(joint.initial,mfs)
    expected=a.scale(a.add(a.add(a.power(x,3),a.power(y,3)),
         a.mul(a.add(a.const(1),ci),a.add(a.mul(a.power(x,2),y),a.mul(x,a.power(y,2))))),Q(1,8))
    assert pp==expected and a.add(pp,pm)==a.scale(a.add(x,y),Q(1,2))
    psum,msum=add_all(pfs),add_all(mfs)
    assert a.add(psum,msum)==a.scale(a.add(x,y),12)
    G=a.scale(a.add(a.add(a.power(x,2),a.power(y,2)),
           a.mul(a.mul(x,y),a.add(add_all(ifs),a.const(-1)))),Q(1,12))
    assert psum==a.mul(a.scale(a.add(x,y),12),G)
    # The positive G-sampler has branch weights 1/12,1/12,13/24,7/24.
    shifted=[(10*r-1)*Q(2,13) for r in inner.readout]
    assert all(0<=r<=1 for r in shifted)
    assert sum((Q(1,12),Q(1,12),Q(13,24),Q(7,24)))==1
    assert len(native.initial)==25 and all(p==Q(1,25) for p in native.initial.values())
    assert sum(joint.readout)==Q(53,4) and sum(rm)==Q(43,4)
    assert joint.readout[0]==rm[0]==0
    assert all(r+s==1 for r,s in zip(joint.readout[1:],rm[1:]))
    for letter in c.ALPHABET:
        T=joint.transitions[letter];M=native.transitions[letter]
        assert all(sum((c.Poly.of(p) for p in row.values()),c.ZERO)==c.ONE for row in T)
        assert T[0]=={0:Q(1)}
        for i in range(25):
            for j in range(25):assert c.Poly.of(M[i].get(j,0))==c.Poly.of(T[j].get(i,0))*Q(1,25)
            assert sum((c.Poly.of(M[j].get(i,0)) for j in range(25)),c.ZERO)==c.Poly.of(Q(1,25))
        assert all(0 not in M[i] for i in range(1,25))
        rx=Q(1,2) if letter=='A' else Q(1)
        assert M[2]=={2:rx**3/25}
    assert native.transitions['S'][0]=={j:p/14 for j,p in enumerate(joint.readout) if p}
    for row in native.transitions['S'][1:]:assert row=={j:p/336 for j,p in enumerate(rm) if p}
    assert all(0 not in row for row in native.transitions['S'])
    assert sum(native.transitions['S'][0].values())==Q(53,56)
    assert all(sum(row.values())==Q(43,1344) for row in native.transitions['S'][1:])
    for i,row in enumerate(native.transitions['C']):assert row==({2:joint.initial[i]} if i in joint.initial else {})
    assert native.transitions['C'][2]=={2:Q(1,8)}
    assert sum(native.readout)==1
    start_minor=-native.transitions['S'][0][2]*native.transitions['S'][1][1]
    assert start_minor==Q(-1,4704)
    # Affine-kernel positivity on its entire enclosing parameter box.
    for dh,zh,dg,zg in product((Q(0),Q(1,8)),(Q(0),Q(5,7)),(Q(0),Q(1,8)),(Q(0),Q(5,7))):
        for p,q in ((0,0),(2,0),(0,2)):
            u=(zh+dh*p)/2;v=(zg+dg*q)/2
            assert min(1-u-v,u,v)>=0
    detcert=determinants(joint,inner,native)
    report={'native_states':25,'joint_core_states':25,'selector_states':0,
       'source_sha256':hashlib.sha256(Path(n.__file__).read_bytes()).hexdigest(),
       'parameter_order':['dh','zh','dg','zg'],
       'ordinary_native_scale':'1/25','uniform_prior':'1/25',
       'ordinary_column_sums':'1/25','fixed_anchored_column':0,'closed_live_states':list(range(1,25)),
       'start_row_O_sum':'53/56','start_live_row_sum':'43/1344',
       'start_rank':2,'start_minor':{'rows':[0,1],'columns':[1,2],'value':str(start_minor)},
       'finish_rank':1,'finish_target':2,'finish_target_self_probability':'1/8',
       'all_joint_readout_identities_verified':True,'initialized_P_formula_verified':True,
       'joint_total_readout_sum':'12*(x+y)','middle_posterior_G_formula_verified':True,
       'middle_G_positive_sampler_readouts':[str(r) for r in shifted],
       'middle_G_sampler_weights':['1/12','1/12','13/24','7/24'],
       'ordinary_invertibility':detcert,
       'full_matrix_alphabet':list(native.transitions),'state_names':names,
       'joint_core':serialize(joint),'joint_minus_readout':[str(r) for r in rm],
       'native_plant':serialize(native)}
    assert set(report['native_plant']['transitions'])==set('abABtSC')
    out=json.dumps(report,sort_keys=True,indent=2)+'\n'
    target=Path(__file__).with_name('native_25_certificate.json');target.write_text(out)
    print(json.dumps({k:report[k] for k in ('native_states','selector_states','all_joint_readout_identities_verified',
            'middle_posterior_G_formula_verified','full_matrix_alphabet')},indent=2))
    print('certificate_sha256:',hashlib.sha256(out.encode()).hexdigest())
    print('certificate:',target)


if __name__=='__main__':main()
