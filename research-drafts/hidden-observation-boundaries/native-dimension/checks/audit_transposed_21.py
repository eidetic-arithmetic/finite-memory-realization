"""Independent all-word polynomial certificate for the native21 plant."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path
import hashlib,json
import certify_symmetry_quotient as c
import audit_compact_receiver as a
import native_21_receiver as n


def addall(fs):
    out={}
    for f in fs:out=a.add(out,f)
    return out


def prefixed(f,letter):
    return a.prefixed(f,'t' if letter=='t' else ('a' if letter=='A' else 'b'))


def verify(machine,fs):
    assert len(fs)==len(machine.readout)
    for i,f in enumerate(fs):
        assert sum((v for e,v in f.items() if not e[4]),c.ZERO)==c.Poly.of(machine.readout[i])
        for letter in ('A','B','t'):
            actual=addall(a.scale(fs[j],p) for j,p in machine.transitions[letter][i].items())
            assert actual==prefixed(f,letter),(i,letter)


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
    inner=n.build_shifted(parameters)
    s,t,_,_,Z,U,V=[a.var(v) for v in a.VARIABLES]
    x,y=a.power(s,2),a.power(t,2);st=a.mul(s,t)
    vertices=[Z,a.add(Z,a.scale(U,2)),a.add(Z,a.scale(V,-2))]
    fracfs=[a.add(a.const(Q(1,2)),a.scale(a.mul(vertices[i],vertices[j]),Q(1,16)))
            for i,j in combinations_with_replacement(range(3),2)]
    innerfs=fracfs+[a.add(a.const(Q(1,2)),a.scale(st,Q(-1,16))),a.const(Q(1,2))]
    verify(inner,innerfs)
    cc=a.scale(a.add(a.power(a.add(Z,a.scale(V,-1)),2),a.scale(st,-1)),Q(1,16))
    assert a.initial_function(inner.initial,innerfs)==a.scale(a.add(a.const(1),cc),Q(1,2))
    plusfs=[{}];minusfs=[{}]
    for z in (x,y):
        cube=a.power(z,3);gamma=a.mul(a.mul(z,x),y)
        plusfs += [{},cube]+[a.mul(gamma,f) for f in innerfs]
        minusfs += [z,a.add(z,a.scale(cube,-1))]+[
            a.add(z,a.scale(a.mul(gamma,f),-1)) for f in innerfs]
    verify(joint,plusfs)
    verify(n.Machine(joint.initial,joint.transitions,rm),minusfs)
    expected=a.scale(a.add(a.add(a.power(x,3),a.power(y,3)),
        a.mul(a.add(a.const(1),cc),a.add(a.mul(a.power(x,2),y),a.mul(x,a.power(y,2))))),Q(1,8))
    plus=a.initial_function(joint.initial,plusfs)
    minus=a.initial_function(joint.initial,minusfs)
    assert plus==expected and a.add(plus,minus)==a.scale(a.add(x,y),Q(1,2))
    sumfrac=addall(fracfs)
    G=a.scale(a.add(a.add(a.power(x,2),a.power(y,2)),
        a.mul(a.mul(x,y),a.add(sumfrac,a.scale(st,Q(-1,16))))),Q(1,10))
    assert addall(plusfs)==a.scale(a.mul(a.add(x,y),G),10)
    assert addall(plusfs+minusfs)==a.scale(a.add(x,y),10)
    # This shifted uniform fraction readout is pointwise in [0,1].
    vread=[r-Q(1,96) for r in inner.readout[:6]]
    fracT={letter:[{j:p for j,p in row.items() if j<6} for row in inner.transitions[letter][:6]]
           for letter in ('A','B','t')}
    vm=n.Machine({i:Q(1,6) for i in range(6)},fracT,vread)
    vfs=[a.add(f,a.const(Q(-1,96))) for f in fracfs]
    verify(vm,vfs)
    assert all(0<=r<=1 for r in vread)
    Vseries=a.initial_function(vm.initial,vfs)
    Gterms=[a.power(x,2),a.power(y,2),a.mul(a.mul(x,y),Vseries),
            a.mul(a.mul(x,y),a.compl(st)),{}]
    weights=[Q(k,160) for k in (16,16,96,1,31)]
    assert sum(weights)==1
    assert G==addall(a.scale(f,p) for f,p in zip(Gterms,weights))
    assert all(sum((c.Poly.of(p) for p in row.values()),c.ZERO)==c.ONE
               for rows in joint.transitions.values() for row in rows)
    assert all(all(p>=0 for p in row.values()) for letter,rows in joint.transitions.items()
               if letter!='t' for row in rows)
    B={letter:[{j:c.Poly.of(p)*21 for j,p in row.items()} for row in rows]
       for letter,rows in native.transitions.items() if letter not in 'SC'}
    S=native.transitions['S'];C=native.transitions['C'];K=Q(11)
    rp=joint.readout;live_row={j:p/(20*K) for j,p in enumerate(rm) if p}
    assert sum(rp)==Q(83,8) and sum(rm)==Q(77,8)
    assert S[0]=={j:p/K for j,p in enumerate(rp) if p}
    assert all(row==live_row for row in S[1:])
    assert sum(S[0].values())==Q(83,88)
    assert all(sum(row.values())==Q(77,1760) for row in S[1:])
    assert all(0 not in row for row in S)
    for letter,rows in B.items():
        assert all(sum((row.get(j,c.ZERO) for row in rows),c.ZERO)==c.ONE for j in range(21))
        assert all(rows[i].get(0,c.ZERO)==(c.ONE if i==0 else c.ZERO) for i in range(21))
        actual=matmul(rows,S);expected_rows=[]
        for i,row in enumerate(rows):
            live_mass=sum((p for j,p in row.items() if j),c.ZERO)
            new={}
            for j,p in enumerate(rp):
                if i==0 and p:c.sparse_add(new,j,p/K)
            for j,p in enumerate(rm):
                if p:c.sparse_add(new,j,live_mass*(p/(20*K)))
            expected_rows.append(new)
        assert actual==expected_rows
        SB=matmul(S,rows);SBS=matmul(SB,S)
        assert all(0 not in row for row in SB)
        assert SBS==[{j:sum(row.values(),c.ZERO)*p for j,p in live_row.items()} for row in SB]
        rho_x=Q(1,4) if letter=='A' else Q(1)
        assert rows[2]=={2:c.Poly.of(rho_x**3)}
    nu=[joint.initial.get(i,Q(0)) for i in range(21)]
    assert sum(nu)==1 and nu[2]==Q(1,8)
    assert all(row==({2:nu[i]} if nu[i] else {}) for i,row in enumerate(C))
    assert all(p==Q(1,21) for p in native.initial.values())
    start_minor=S[0].get(2,0)*S[1].get(1,0)-S[0].get(1,0)*S[1].get(2,0)
    assert start_minor==Q(1,2420)
    report={
        'native_states':21,'joint_states':21,'inner_shifted_states':8,
        'parameter_order':['dh','zh','dg','zg'],
        'source_sha256':hashlib.sha256(Path(n.__file__).read_bytes()).hexdigest(),
        'tied_rates':{'s_A':'1/2','t_B':'1/2','x_A':'1/4','y_B':'1/4'},
        'inner_c':'((p-q)^2-st)/16','shifted_inner_identity_verified':True,
        'joint_two_output_profiles_verified':True,'P_plus_minus_verified':True,
        'middle_posterior_G_verified':True,'G_stochastic_sampler_verified':True,
        'G_mixture_weights':list(map(str,weights)),
        'G_mixture_terms':['x^2','y^2','xy*V_shifted_uniform_fraction','xy*(1-st)','zero'],
        'unscaled_transpose_column_stochastic_verified':True,
        'O_indicator_invariance_verified':True,'prefix_mixture_identity_verified':True,
        'second_start_rank_one_identity_verified':True,'finish_rank_one_verified':True,
        'start_rank':2,'start_minor':'1/2420','first_S_survival_without_prefix':'20/231',
        'ordinary_prior_eigenvalue':'1/21','conditional_C_first_survival':'1/21',
        'prefix_mu':'B_u 1_L/20; may have positive O coordinate',
        'post_S_posterior':'e_O G(reverse(v)) + mu(u)*(1-G(reverse(v)))',
        'post_S_then_C_posterior':'e_O F(reverse(v)) + mu(u)*(1-F(reverse(v)))',
        'native_validity_domain':'Nonerasing base8 digits2,5:0<dh,dg<=1/8,0<zh,zg<=5/7. Triangle rows have positive barycentric entries; all other joint rows are explicitly nonnegative.',
        'readout':list(map(str,nu)),'state_names':names,
        'joint_initial':[[i,str(p)] for i,p in sorted(joint.initial.items())],
        'joint_readout_plus':list(map(str,rp)),'joint_readout_minus':list(map(str,rm)),
        'native_initial':[[i,str(p)] for i,p in sorted(native.initial.items())],
        'transitions':{letter:[[[j,c.Poly.of(p).as_json()] for j,p in sorted(row.items())] for row in rows]
                       for letter,rows in native.transitions.items()}}
    output=json.dumps(report,sort_keys=True,indent=2)+'\n'
    path=Path(__file__).with_name('transposed_21_audit_certificate.json');path.write_text(output)
    print(json.dumps({k:report[k] for k in ('native_states','shifted_inner_identity_verified',
        'joint_two_output_profiles_verified','middle_posterior_G_verified',
        'G_stochastic_sampler_verified','prefix_mixture_identity_verified',
        'second_start_rank_one_identity_verified','finish_rank_one_verified')},indent=2))
    print('certificate_sha256:',hashlib.sha256(output.encode()).hexdigest())
    print('certificate:',path)


if __name__=='__main__':main()
