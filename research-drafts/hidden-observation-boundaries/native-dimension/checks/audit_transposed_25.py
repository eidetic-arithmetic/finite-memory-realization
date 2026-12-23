"""Independent universal audit of the selector-free transposed 25-state plant."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path
import hashlib,json
import certify_symmetry_quotient as c
import audit_compact_receiver as a
import native_25_receiver as n


def addall(fs):
    out={}
    for f in fs:out=a.add(out,f)
    return out


def matmul(A,B):
    out=[]
    for row in A:
        new={}
        for j,p in row.items():
            for k,q in B[j].items():c.sparse_add(new,k,c.Poly.of(p)*q)
        out.append(new)
    return out


def main():
    parameters={'t':tuple(c.Poly.variable(i) for i in range(4))}
    native,joint,rm,names=n.build_native(parameters)
    inner=n.build_inner(parameters)
    s,t,x,y,Z,U,V=[a.var(v) for v in a.VARIABLES]
    vs=[Z,a.add(Z,a.scale(U,2)),a.add(Z,a.scale(V,-2))]
    innerfs=[a.add(a.const(Q(1,2)),a.scale(a.mul(vs[i],vs[j]),Q(1,16)))
             for i,j in combinations_with_replacement(range(3),2)]
    innerfs += [a.add(a.const(Q(1,2)),a.scale(a.power(s,2),Q(1,4))),
                a.add(a.const(Q(1,2)),a.scale(a.power(t,2),Q(1,4))),
                a.add(a.const(Q(1,2)),a.scale(a.mul(s,t),Q(-1,8))),a.const(Q(1,2))]
    plusfs=[{}];minusfs=[{}]
    for z in (x,y):
        cube=a.power(z,3);gamma=a.mul(a.mul(z,x),y)
        plusfs += [{},cube]+[a.mul(gamma,f) for f in innerfs]
        minusfs += [z,a.add(z,a.scale(cube,-1))]+[
            a.add(z,a.scale(a.mul(gamma,f),-1)) for f in innerfs]
    a.verify_semantics(inner,innerfs)
    a.verify_semantics(joint,plusfs)
    other=n.Machine(joint.initial,joint.transitions,rm)
    a.verify_semantics(other,minusfs)
    cc=a.scale(a.add(a.add(a.add(a.power(s,2),a.scale(a.mul(s,t),-1)),a.power(t,2)),
                    a.power(a.add(Z,a.scale(V,-1)),2)),Q(1,16))
    expected=a.scale(a.add(a.add(a.power(x,3),a.power(y,3)),
        a.mul(a.add(a.const(1),cc),a.add(a.mul(a.power(x,2),y),a.mul(x,a.power(y,2))))),Q(1,8))
    plus=a.initial_function(joint.initial,plusfs)
    minus=a.initial_function(joint.initial,minusfs)
    assert plus==expected and a.add(plus,minus)==a.scale(a.add(x,y),Q(1,2))
    sumu=addall(innerfs)
    G=a.scale(a.add(a.add(a.power(x,2),a.power(y,2)),
                   a.mul(a.add(sumu,a.const(-1)),a.mul(x,y))),Q(1,12))
    assert addall(plusfs)==a.scale(a.mul(a.add(x,y),G),12)
    assert addall(plusfs+minusfs)==a.scale(a.add(x,y),12)
    # A finite stochastic sampler for G, independent of the PCP answer.
    vread=[(20*r-2)/13 for r in inner.readout]
    assert all(0<=r<=1 for r in vread)
    vfs=[a.scale(a.add(a.scale(f,20),a.const(-2)),Q(1,13)) for f in innerfs]
    vm=n.Machine({i:Q(1,10) for i in range(10)},inner.transitions,vread)
    a.verify_semantics(vm,vfs)
    Vseries=a.initial_function(vm.initial,vfs)
    assert Vseries==a.scale(a.add(sumu,a.const(-1)),Q(2,13))
    Gsample=a.add(a.scale(a.power(x,2),Q(1,12)),
                 a.add(a.scale(a.power(y,2),Q(1,12)),a.scale(a.mul(a.mul(x,y),Vseries),Q(13,24))))
    assert G==Gsample and Q(1,12)+Q(1,12)+Q(13,24)+Q(7,24)==1
    B={letter:[{j:c.Poly.of(p)*25 for j,p in row.items()} for row in rows]
       for letter,rows in native.transitions.items() if letter not in 'SC'}
    S=native.transitions['S'];C=native.transitions['C'];K=Q(14)
    rp=joint.readout;live_row={j:p/(24*K) for j,p in enumerate(rm) if p}
    assert sum(rp)==Q(53,4) and sum(rm)==Q(43,4)
    assert S[0]=={j:p/K for j,p in enumerate(rp) if p}
    assert all(row==live_row for row in S[1:])
    assert all(0 not in row and sum(row.values())<=1 for row in S)
    for letter,rows in B.items():
        assert all(sum((row.get(j,c.ZERO) for row in rows),c.ZERO)==c.ONE for j in range(25))
        assert all(rows[i].get(0,c.ZERO)==(c.ONE if i==0 else c.ZERO) for i in range(25))
        # Exact affine mixture identity for one prefix letter; the two
        # preceding invariances extend it to every ordinary prefix.
        actual=matmul(rows,S);expected_rows=[]
        for i,row in enumerate(rows):
            live_mass=sum((p for j,p in row.items() if j),c.ZERO)
            new={}
            for j,p in enumerate(rp):
                if i==0 and p:c.sparse_add(new,j,p/K)
            for j,p in enumerate(rm):
                if p:c.sparse_add(new,j,live_mass*(p/(24*K)))
            expected_rows.append(new)
        assert actual==expected_rows
        # A second start has common target law, irrespective of history.
        SB=matmul(S,rows);SBS=matmul(SB,S)
        assert all(0 not in row for row in SB)
        expectedSBS=[{j:sum(row.values(),c.ZERO)*p for j,p in live_row.items()} for row in SB]
        assert SBS==expectedSBS
        rho_x=Q(1,2) if letter=='A' else Q(1)
        assert rows[2]=={2:c.Poly.of(rho_x**3)}
    nu=[joint.initial.get(i,Q(0)) for i in range(25)]
    assert sum(nu)==1 and nu[2]==Q(1,8)
    assert all(row==({2:nu[i]} if nu[i] else {}) for i,row in enumerate(C))
    assert all(p==Q(1,25) for p in native.initial.values())
    start_minor=S[0].get(2,0)*S[1].get(1,0)-S[0].get(1,0)*S[1].get(2,0)
    assert start_minor==Q(1,4704)
    report={
        'native_states':25,'joint_states':25,'parameter_order':['dh','zh','dg','zg'],
        'source_sha256':hashlib.sha256(Path(n.__file__).read_bytes()).hexdigest(),
        'joint_two_output_profiles_verified':True,'P_plus_minus_verified':True,
        'middle_posterior_G_verified':True,'G_stochastic_sampler_verified':True,
        'G_mixture_weights':['1/12','1/12','13/24','7/24'],
        'unscaled_transpose_column_stochastic_verified':True,
        'O_indicator_invariance_verified':True,
        'prefix_mixture_identity_verified':True,
        'second_start_rank_one_identity_verified':True,
        'finish_rank_one_verified':True,'start_rank':2,'start_minor':'1/4704',
        'first_S_survival_without_prefix':'12/175',
        'ordinary_prior_eigenvalue':'1/25','conditional_C_first_survival':'1/25',
        'prefix_mu':'B_u 1_L/24; may have positive O coordinate',
        'post_S_posterior':'e_O G(reverse(v)) + mu(u)*(1-G(reverse(v)))',
        'post_S_then_C_posterior':'e_O F(reverse(v)) + mu(u)*(1-F(reverse(v)))',
        'readout':[str(p) for p in nu],'state_names':names,
        'joint_initial':[[i,str(p)] for i,p in sorted(joint.initial.items())],
        'joint_readout_plus':[str(r) for r in rp],
        'joint_readout_minus':[str(r) for r in rm],
        'native_initial':[[i,str(p)] for i,p in sorted(native.initial.items())],
        'transitions':{letter:[[[j,c.Poly.of(p).as_json()] for j,p in sorted(row.items())] for row in rows]
                       for letter,rows in native.transitions.items()}}
    output=json.dumps(report,sort_keys=True,indent=2)+'\n'
    path=Path(__file__).with_name('transposed_25_audit_certificate.json');path.write_text(output)
    print(json.dumps({k:report[k] for k in ('native_states','joint_two_output_profiles_verified',
        'middle_posterior_G_verified','G_stochastic_sampler_verified','prefix_mixture_identity_verified',
        'second_start_rank_one_identity_verified','finish_rank_one_verified')},indent=2))
    print('certificate_sha256:',hashlib.sha256(output.encode()).hexdigest())
    print('certificate:',path)


if __name__=='__main__':main()
