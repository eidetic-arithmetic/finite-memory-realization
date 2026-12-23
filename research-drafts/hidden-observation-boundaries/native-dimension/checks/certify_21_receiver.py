"""Universal exact certificate for the 21-state finite-receiver reduction.

Companions: native_21_receiver.py, native_50_receiver.py,
certify_symmetry_quotient.py, audit_compact_receiver.py. Standard library only.
The certificate checks every tile over four formal parameters and records
the exact identities used by the positive-margin good-case proof.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement,product
from pathlib import Path
import hashlib,json
import certify_symmetry_quotient as c
import audit_compact_receiver as a
import native_21_receiver as n
from native_50_receiver import Machine

ALPHABET='ABt'


def total(fs):
    out={}
    for f in fs:out=a.add(out,f)
    return out


def power(p,k):
    out=c.ONE
    for _ in range(k):out*=p
    return out


def determinant(matrix):
    A=[list(row) for row in matrix];out=Q(1)
    for j in range(len(A)):
        pivot=next((i for i in range(j,len(A)) if A[i][j]),None)
        if pivot is None:return Q(0)
        if pivot!=j:A[j],A[pivot]=A[pivot],A[j];out=-out
        d=A[j][j];out*=d
        for i in range(j+1,len(A)):
            t=A[i][j]/d
            for k in range(j,len(A)):A[i][k]-=t*A[j][k]
    return out


def observations():
    s,t,_,_,Z,U,V=[a.var(v) for v in a.VARIABLES];x,y=a.power(s,2),a.power(t,2)
    vals=[Z,a.add(Z,a.scale(U,2)),a.add(Z,a.scale(V,-2))]
    inner=[a.add(a.const(Q(1,2)),a.scale(a.mul(vals[i],vals[j]),Q(1,16)))
           for i,j in combinations_with_replacement(range(3),2)]
    inner += [a.add(a.const(Q(1,2)),a.scale(a.mul(s,t),Q(-1,16))),a.const(Q(1,2))]
    plus=[{}];minus=[{}]
    for z in (x,y):
        gamma=a.mul(a.mul(z,x),y);cube=a.power(z,3)
        plus += [{},cube]+[a.mul(gamma,f) for f in inner]
        minus += [z,a.add(z,a.scale(cube,-1))]+[a.add(z,a.scale(a.mul(gamma,f),-1)) for f in inner]
    return inner,plus,minus


def prefixed(f,letter):
    if letter=='t':return a.prefixed(f,letter)
    imgs=[a.var(v) for v in a.VARIABLES];idx=0 if letter=='A' else 1
    imgs[idx]=a.scale(imgs[idx],Q(1,2));out={}
    for e,coefficient in f.items():
        term=a.const(coefficient)
        for g,k in zip(imgs,e):term=a.mul(term,a.power(g,k))
        out=a.add(out,term)
    return out


def verify_semantics(machine,fs):
    assert len(fs)==len(machine.readout)
    for i,f in enumerate(fs):
        assert not any(e[2] or e[3] for e in f)
        assert sum((v for e,v in f.items() if not e[4]),c.ZERO)==c.Poly.of(machine.readout[i])
        for letter in ALPHABET:
            actual={}
            for j,p in machine.transitions[letter][i].items():actual=a.add(actual,a.scale(fs[j],p))
            assert actual==prefixed(f,letter),(i,letter)


def serialize(machine):
    return {'initial':[[i,str(p)] for i,p in sorted(machine.initial.items())],
            'readout':[str(p) for p in machine.readout],
            'transitions':{letter:[[[j,c.Poly.of(p).as_json()] for j,p in sorted(row.items())]
                                  for row in rows] for letter,rows in machine.transitions.items()}}


def determinants(joint,inner):
    dh,zh,dg,zg=[c.Poly.variable(i) for i in range(4)]
    vertices=((0,0),(2,0),(0,2));B=[]
    for i,j in combinations_with_replacement(range(3),2):
        p,q=vertices[i];pp,qq=vertices[j]
        B.append([Q(1),Q(p+pp,2),Q(q+qq,2),Q(p*pp),Q(p*qq+q*pp,2),Q(q*qq)])
    assert determinant(B)==32
    U=[[c.ZERO for _ in range(6)] for _ in range(6)]
    for i,v in enumerate((c.ONE,dh,dg,dh*dh,dh*dg,dg*dg)):U[i][i]=v
    U[0][1]=zh;U[0][2]=zg;U[0][3]=zh*zh;U[1][3]=2*zh*dh
    U[0][4]=zh*zg;U[1][4]=dh*zg;U[2][4]=zh*dg
    U[0][5]=zg*zg;U[2][5]=2*zg*dg
    for i in range(6):
        for j in range(6):
            lhs=sum((c.Poly.of(p)*B[k][j] for k,p in inner.transitions['t'][i].items()),c.ZERO)
            rhs=sum((B[i][k]*U[k][j] for k in range(6)),c.ZERO)
            assert lhs==rhs
    blocks=[[0],[1],[2],list(range(3,11)),[11],[12],list(range(13,21))]
    bi={i:k for k,block in enumerate(blocks) for i in block};out={}
    for letter in ALPHABET:
        rows=joint.transitions[letter]
        assert all(all(bi[j]<=bi[i] for j in row) for i,row in enumerate(rows))
        rx=Q(1,4) if letter=='A' else Q(1);ry=Q(1,4) if letter=='B' else Q(1)
        detH=power(dh*dg,4) if letter=='t' else c.Poly.of(Q(1,2))
        assert all(all((j<6)==(i<6) for j in row) for i,row in enumerate(inner.transitions[letter]))
        assert inner.transitions[letter][7]=={7:Q(1)}
        if letter=='t':assert inner.transitions[letter][6]=={6:Q(1)}
        else:
            assert all(inner.transitions[letter][i]=={i:Q(1)} for i in range(6))
            assert inner.transitions[letter][6]=={6:Q(1,2),7:Q(1,2)}
        det=c.ONE
        for block in blocks:
            if len(block)==1:det*=c.Poly.of(rows[block[0]].get(block[0],0))
            else:
                rho=rx if block[0]==3 else ry;gamma=rho*rx*ry
                for i,state in enumerate(block):
                    actual={j-block[0]:p for j,p in rows[state].items() if j in block}
                    expected={j:gamma*p for j,p in inner.transitions[letter][i].items()}
                    assert actual==expected
                det*=gamma**8*detH
        assert det==(rx*ry)**28*detH*detH
        out[letter]=(det*Q(1,21**21)).as_json()
    return {'moment_change_of_basis_determinant':'32','joint_block_triangular_verified':True,
            'ordinary_native_determinants':out,
            'formula':'21^-21*(rho_x*rho_y)^28*det(H8_letter)^2'}


def positive_margin_identities():
    # Bernstein identity, after clearing D²(D-1); variables are relabeled.
    D,i,j,d,alpha,beta,_=[a.var(v) for v in a.VARIABLES]
    Dm=a.add(D,a.const(-1));im=a.add(i,a.const(-1));jm=a.add(j,a.const(-1))
    grid=a.mul(a.power(total([a.mul(d,D),a.mul(alpha,i),a.scale(a.mul(beta,j),-1)]),2),Dm)
    bern=total([a.mul(a.mul(a.power(d,2),a.power(D,2)),Dm),
        a.scale(a.mul(a.mul(a.mul(a.mul(d,alpha),i),D),Dm),2),
        a.scale(a.mul(a.mul(a.mul(a.mul(d,beta),j),D),Dm),-2),
        a.mul(a.mul(a.mul(a.power(alpha,2),i),im),D),
        a.mul(a.mul(a.mul(a.power(beta,2),j),jm),D),
        a.scale(a.mul(a.mul(a.mul(a.mul(alpha,beta),i),j),Dm),-2)])
    deficit=total([a.mul(a.mul(a.power(alpha,2),i),a.add(D,a.scale(i,-1))),
                   a.mul(a.mul(a.power(beta,2),j),a.add(D,a.scale(j,-1)))])
    assert a.add(grid,a.scale(bern,-1))==deficit
    # The threshold decomposition is a polynomial identity in seven variables.
    x0,y0,z0,X,Y,Z,q=[a.var(v) for v in a.VARIABLES]
    x=a.mul(x0,X);y=a.mul(y0,Y);st=a.mul(z0,Z)
    target=total([a.scale(a.power(x,2),Q(1,4)),a.scale(a.power(y,2),Q(1,4)),
                  a.scale(a.mul(a.mul(x,y),a.add(q,a.scale(st,-1))),Q(1,64))])
    branches=total([a.scale(a.mul(a.power(x0,2),a.power(X,2)),Q(1,4)),
                    a.scale(a.mul(a.power(y0,2),a.power(Y,2)),Q(1,4)),
                    a.scale(a.mul(a.mul(a.mul(x0,y0),a.mul(X,Y)),a.add(q,a.scale(z0,-1))),Q(1,64)),
                    a.scale(a.mul(a.mul(a.mul(a.mul(x0,y0),z0),a.mul(X,Y)),a.compl(Z)),Q(1,64))])
    assert target==branches
    return {'bernstein_quadratic_identity_verified':True,
            'bernstein_deficit':'[alpha²*u(1-u)+beta²*v(1-v)]/(D-1)',
            'positive_margin':'If delta²>=eta² on every FIFO cube, choose D-1>1/eta²; then every readout is in[eta²/2,1].',
            'threshold_branch_identity_verified':True,
            'threshold_requirement':'z0=2^-K<epsilon<=every Q readout',
            'threshold_weights':['x0²/4','y0²/4','x0*y0*(1-z0)/64','x0*y0*z0/64'],
            'third_branch_readout':'(q-z0)/(1-z0)',
            'weight_sum_bound':'33/64',
            'prethreshold_readout_bounds':'31*x*y/64 <= F(q,n,m) <=33/64 for q in[0,1]'}


def grid_certificate():
    rho=Q(1,2)
    def kernel(i,j):return (rho**(4*i)+rho**(4*j)-rho**(3*i+3*j)/16)/4
    for i,j in product(range(9),repeat=2):
        assert 4*kernel(i,j)==rho**(4*i)+rho**(4*j)-rho**(3*j)*rho**(3*i)/16
    minor=determinant([[kernel(i,j) for j in range(3)] for i in range(3)])
    assert minor and determinant([[kernel(i,j) for j in range(4)] for i in range(4)])==0
    return {'rho':'1/2','ordinary_rank':3,'minor_012':str(minor),
            'formula':'4K(n,m)=rho^(4n)+rho^(4m)-rho^(3n+3m)/16',
            'column_coordinates':['U_m=1','W_m=rho^(4m)','V_m=rho^(3m)'],
            'column_sequence':'U*rho^(4n)+W-V*rho^(3n)/16',
            'necessary_nonnegative_sequence_conditions':['W>=0','W=0 implies V<=0'],
            'polyhedral_cone_consequence':'V<=C*W for one finite C',
            'contradiction':'V_m/W_m=rho^(-m) is unbounded',
            'scope':'Exact algebra checked here; the infinite cone proof is in positive_margin_construction.tex.'}


def main():
    params={'t':tuple(c.Poly.variable(i) for i in range(4))}
    native,joint,rm,names=n.build_native(params);inner=n.build_shifted(params)
    ifs,pfs,mfs=observations()
    verify_semantics(inner,ifs);verify_semantics(joint,pfs)
    verify_semantics(Machine(joint.initial,joint.transitions,rm),mfs)
    s,t,_,_,Z,U,V=[a.var(v) for v in a.VARIABLES];x,y=a.power(s,2),a.power(t,2)
    ci=a.scale(total([a.power(a.add(Z,a.scale(V,-1)),2),a.scale(a.mul(s,t),-1)]),Q(1,16))
    assert a.initial_function(inner.initial,ifs)==a.scale(a.add(a.const(1),ci),Q(1,2))
    expected=a.scale(total([a.power(x,3),a.power(y,3),
             a.mul(a.add(a.const(1),ci),a.add(a.mul(a.power(x,2),y),a.mul(x,a.power(y,2))))]),Q(1,8))
    pp=a.initial_function(joint.initial,pfs);pm=a.initial_function(joint.initial,mfs)
    assert pp==expected and a.add(pp,pm)==a.scale(a.add(x,y),Q(1,2))
    psum,msum=total(pfs),total(mfs)
    assert a.add(psum,msum)==a.scale(a.add(x,y),10)
    G=a.scale(total([a.power(x,2),a.power(y,2),
        a.mul(a.mul(x,y),a.add(total(ifs[:6]),a.scale(a.mul(s,t),Q(-1,16))))]),Q(1,10))
    assert psum==a.mul(a.scale(a.add(x,y),10),G)
    weights=[Q(k,160) for k in (16,16,96,1,31)]
    shifted=[r-Q(1,96) for r in inner.readout[:6]]
    assert sum(weights)==1 and all(0<=r<=1 for r in shifted)
    assert len(native.initial)==21 and all(p==Q(1,21) for p in native.initial.values())
    assert sum(joint.readout)==Q(83,8) and sum(rm)==Q(77,8)
    assert joint.readout[0]==rm[0]==0 and all(r+s==1 for r,s in zip(joint.readout[1:],rm[1:]))
    for letter in ALPHABET:
        T=joint.transitions[letter];M=native.transitions[letter]
        assert all(sum((c.Poly.of(p) for p in row.values()),c.ZERO)==c.ONE for row in T)
        assert T[0]=={0:Q(1)}
        for i in range(21):
            for j in range(21):assert c.Poly.of(M[i].get(j,0))==c.Poly.of(T[j].get(i,0))*Q(1,21)
            assert sum((c.Poly.of(M[j].get(i,0)) for j in range(21)),c.ZERO)==c.Poly.of(Q(1,21))
        assert all(0 not in M[i] for i in range(1,21))
        rx=Q(1,4) if letter=='A' else Q(1)
        assert M[2]=={2:rx**3/21}
    assert native.transitions['S'][0]=={j:p/11 for j,p in enumerate(joint.readout) if p}
    assert all(row=={j:p/220 for j,p in enumerate(rm) if p} for row in native.transitions['S'][1:])
    assert all(0 not in row for row in native.transitions['S'])
    assert sum(native.transitions['S'][0].values())==Q(83,88)
    assert all(sum(row.values())==Q(77,1760) for row in native.transitions['S'][1:])
    for i,row in enumerate(native.transitions['C']):assert row==({2:joint.initial[i]} if i in joint.initial else {})
    assert native.transitions['C'][2]=={2:Q(1,8)} and sum(native.readout)==1
    start_minor=-native.transitions['S'][0][2]*native.transitions['S'][1][1]
    assert start_minor==Q(-1,2420)
    for dh,zh,dg,zg in product((Q(0),Q(1,8)),(Q(0),Q(5,7)),(Q(0),Q(1,8)),(Q(0),Q(5,7))):
        for p,q in ((0,0),(2,0),(0,2)):
            u=(zh+dh*p)/2;v=(zg+dg*q)/2;assert min(1-u-v,u,v)>=0
        concrete,_,_=n.build_joint({'t':(dh,zh,dg,zg)})
        assert all(all(p>=0 for p in row.values()) and sum(row.values())==1
                   for rows in concrete.transitions.values() for row in rows)
    report={'native_states':21,'joint_core_states':21,'selector_states':0,
       'source_sha256':hashlib.sha256(Path(n.__file__).read_bytes()).hexdigest(),
       'parameter_order':['dh','zh','dg','zg'],'clock_rates':{'inner':'1/2','outer':'1/4'},
       'target_c':'((p-q)^2-st)/16','ordinary_native_scale':'1/21','uniform_prior':'1/21',
       'ordinary_column_sums':'1/21','fixed_anchored_column':0,'closed_live_states':list(range(1,21)),
       'start_row_O_sum':'83/88','start_live_row_sum':'77/1760','start_rank':2,
       'start_minor':{'rows':[0,1],'columns':[1,2],'value':str(start_minor)},
       'finish_rank':1,'finish_target':2,'finish_target_self_probability':'1/8',
       'all_joint_readout_identities_verified':True,'initialized_P_formula_verified':True,
       'joint_total_readout_sum':'10*(x+y)','middle_posterior_G_formula_verified':True,
       'middle_G_positive_sampler_weights':[str(r) for r in weights],
       'middle_G_shifted_fraction_readouts':[str(r) for r in shifted],
       'middle_G_positive_sampler_branches':['x^2','y^2','xy*(uniform shifted fraction sampler)',
             'xy*(1-st)','reject'],
       'ordinary_invertibility':determinants(joint,inner),
       'positive_margin_good_case':positive_margin_identities(),'bad_case_grid':grid_certificate(),
       'scalar_signed_rank_bound':41,'joint_signed_rank_bound':861,
       'full_matrix_alphabet':list(native.transitions),'state_names':names,
       'joint_core':serialize(joint),'joint_minus_readout':[str(r) for r in rm],
       'native_plant':serialize(native)}
    assert set(report['native_plant']['transitions'])==set('ABtSC')
    out=json.dumps(report,sort_keys=True,indent=2)+'\n'
    target=Path(__file__).with_name('native_21_certificate.json');target.write_text(out)
    print(json.dumps({k:report[k] for k in ('native_states','selector_states','all_joint_readout_identities_verified',
            'middle_posterior_G_formula_verified','full_matrix_alphabet')},indent=2))
    print('certificate_sha256:',hashlib.sha256(out.encode()).hexdigest())
    print('certificate:',target)


if __name__=='__main__':main()
