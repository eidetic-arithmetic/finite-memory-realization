"""Independent universal audit of the unequal-rate native24 construction.

Every continuation identity is an exact polynomial identity over the four
formal tile parameters.  This certifies all words, not a sampled language.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path
import hashlib,json
import certify_symmetry_quotient as c
import audit_compact_receiver as a
import native_24_receiver as n


def addall(fs):
    out={}
    for f in fs:out=a.add(out,f)
    return out


def prefixed(f,letter):
    if letter=='t':return a.prefixed(f,'t')
    return a.prefixed(f,'a' if letter=='A' else 'b')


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
    inner=n.build_inner(parameters)
    s,t,_,_,Z,U,V=[a.var(v) for v in a.VARIABLES]
    x,y=a.power(s,2),a.power(t,2)
    st=a.mul(s,t)
    vertices=[Z,a.add(Z,a.scale(U,2)),a.add(Z,a.scale(V,-2))]
    fracfs=[a.add(a.const(Q(1,2)),a.scale(a.mul(vertices[i],vertices[j]),Q(1,16)))
            for i,j in combinations_with_replacement(range(3),2)]
    plusfs=[{}];minusfs=[{}]
    for z in (x,y):
        cube=a.power(z,3);gamma=a.mul(a.mul(z,x),y)
        live=[cube]+[a.mul(gamma,f) for f in fracfs]+[
            gamma,a.mul(gamma,z),a.mul(gamma,a.compl(st))]
        plusfs += [{}]+live
        minusfs += [a.scale(z,2)]+[a.add(z,a.scale(f,-1)) for f in live]
    kplus=a.scale(a.mul(a.power(x,2),a.power(y,2)),2)
    plusfs.append(kplus)
    minusfs.append(a.add(a.add(x,y),a.scale(kplus,-1)))
    verify(joint,plusfs)
    verify(n.Machine(joint.initial,joint.transitions,rm),minusfs)
    cc=a.scale(a.add(a.add(a.add(x,a.scale(st,-1)),y),
                    a.power(a.add(Z,a.scale(V,-1)),2)),Q(1,16))
    expected=a.scale(a.add(a.add(a.power(x,3),a.power(y,3)),
        a.mul(a.add(a.const(1),cc),a.add(a.mul(a.power(x,2),y),a.mul(x,a.power(y,2))))),Q(1,8))
    plus=a.initial_function(joint.initial,plusfs)
    minus=a.initial_function(joint.initial,minusfs)
    assert plus==expected
    assert a.add(plus,minus)==a.scale(a.add(x,y),Q(1,2))
    sumfrac=addall(fracfs)
    G=a.scale(a.add(a.add(a.power(x,2),a.power(y,2)),
        a.mul(a.mul(x,y),addall([sumfrac,a.compl(st),x,y]))),Q(1,13))
    assert addall(plusfs)==a.scale(a.mul(a.add(x,y),G),13)
    assert addall(plusfs+minusfs)==a.scale(a.add(x,y),13)
    # Uniform initialization on the six-state fraction block gives sumfrac/6.
    fracT={letter:[{j:p for j,p in row.items() if j<6} for row in inner.transitions[letter][:6]]
           for letter in ('A','B','t')}
    fracmachine=n.Machine({i:Q(1,6) for i in range(6)},fracT,inner.readout[:6])
    verify(fracmachine,fracfs)
    assert all(0<=v<=1 for v in fracmachine.readout)
    Ufrac=a.initial_function(fracmachine.initial,fracfs)
    Gterms=[a.power(x,2),a.power(y,2),a.mul(a.mul(x,y),Ufrac),
            a.mul(a.mul(x,y),a.compl(st)),a.mul(a.power(x,2),y),a.mul(x,a.power(y,2)),{}]
    weights=list(map(lambda n:Q(n,13),(1,1,6,1,1,1,2)))
    assert sum(weights)==1
    assert G==addall(a.scale(f,p) for f,p in zip(Gterms,weights))
    assert all(sum((c.Poly.of(p) for p in row.values()),c.ZERO)==c.ONE
               for rows in joint.transitions.values() for row in rows)
    assert all(all(p>=0 for p in row.values()) for letter,rows in joint.transitions.items()
               if letter!='t' for row in rows)
    B={letter:[{j:c.Poly.of(p)*24 for j,p in row.items()} for row in rows]
       for letter,rows in native.transitions.items() if letter not in 'SC'}
    S=native.transitions['S'];C=native.transitions['C'];K=Q(15)
    rp=joint.readout;live_row={j:p/(23*K) for j,p in enumerate(rm) if p}
    assert sum(rp)==Q(29,2) and sum(rm)==Q(23,2)
    assert S[0]=={j:p/K for j,p in enumerate(rp) if p}
    assert all(row==live_row for row in S[1:])
    assert sum(S[0].values())==Q(29,30)
    assert all(sum(row.values())==Q(1,30) for row in S[1:])
    assert all(0 not in row for row in S)
    for letter,rows in B.items():
        assert all(sum((row.get(j,c.ZERO) for row in rows),c.ZERO)==c.ONE for j in range(24))
        assert all(rows[i].get(0,c.ZERO)==(c.ONE if i==0 else c.ZERO) for i in range(24))
        actual=matmul(rows,S);expected_rows=[]
        for i,row in enumerate(rows):
            live_mass=sum((p for j,p in row.items() if j),c.ZERO)
            new={}
            for j,p in enumerate(rp):
                if i==0 and p:c.sparse_add(new,j,p/K)
            for j,p in enumerate(rm):
                if p:c.sparse_add(new,j,live_mass*(p/(23*K)))
            expected_rows.append(new)
        assert actual==expected_rows
        SB=matmul(S,rows);SBS=matmul(SB,S)
        assert all(0 not in row for row in SB)
        assert SBS==[{j:sum(row.values(),c.ZERO)*p for j,p in live_row.items()} for row in SB]
        rho_x=Q(1,4) if letter=='A' else Q(1)
        assert rows[2]=={2:c.Poly.of(rho_x**3)}
    nu=[joint.initial.get(i,Q(0)) for i in range(24)]
    assert sum(nu)==1 and nu[2]==Q(1,8)
    assert all(row==({2:nu[i]} if nu[i] else {}) for i,row in enumerate(C))
    assert all(p==Q(1,24) for p in native.initial.values())
    start_minor=S[0].get(2,0)*S[1].get(1,0)-S[0].get(1,0)*S[1].get(2,0)
    assert start_minor==Q(2,5175)
    report={
        'native_states':24,'joint_states':24,'parameter_order':['dh','zh','dg','zg'],
        'source_sha256':hashlib.sha256(Path(n.__file__).read_bytes()).hexdigest(),
        'tied_rates':{'s_A':'1/2','t_B':'1/2','x_A':'1/4','y_B':'1/4'},
        'joint_two_output_profiles_verified':True,'P_plus_minus_verified':True,
        'shared_K_profile':['2*x^2*y^2','x+y-2*x^2*y^2'],
        'middle_posterior_G_verified':True,'G_stochastic_sampler_verified':True,
        'G_mixture_weights':list(map(str,weights)),
        'G_mixture_terms':['x^2','y^2','xy*U_uniform_fraction','xy*(1-st)','x^2*y','x*y^2','zero'],
        'unscaled_transpose_column_stochastic_verified':True,
        'O_indicator_invariance_verified':True,'prefix_mixture_identity_verified':True,
        'second_start_rank_one_identity_verified':True,'finish_rank_one_verified':True,
        'start_rank':2,'start_minor':'2/5175','first_S_survival_without_prefix':'13/180',
        'ordinary_prior_eigenvalue':'1/24','conditional_C_first_survival':'1/24',
        'prefix_mu':'B_u 1_L/23; may have positive O coordinate',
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
    path=Path(__file__).with_name('transposed_24_audit_certificate.json');path.write_text(output)
    print(json.dumps({k:report[k] for k in ('native_states','joint_two_output_profiles_verified',
        'middle_posterior_G_verified','G_stochastic_sampler_verified','prefix_mixture_identity_verified',
        'second_start_rank_one_identity_verified','finish_rank_one_verified')},indent=2))
    print('certificate_sha256:',hashlib.sha256(output.encode()).hexdigest())
    print('certificate:',path)


if __name__=='__main__':main()
