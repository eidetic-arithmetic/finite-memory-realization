"""Universal exact certificate for the direct 50-state native construction.

Run with native_50_receiver.py, audit_compact_receiver.py and
certify_symmetry_quotient.py on PYTHONPATH; only the standard library is used.
The full ordinary, S and C matrices are serialized in native_50_certificate.json.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement,product
from pathlib import Path
import hashlib,json
import certify_symmetry_quotient as c
import audit_compact_receiver as a
import native_50_receiver as n


def observations():
    s,t,x,y,Z,U,V=[a.var(v) for v in a.VARIABLES]
    vertices=[Z,a.add(Z,a.scale(U,2)),a.add(Z,a.scale(V,-2))]
    inner=[a.add(a.const(Q(1,2)),a.scale(a.mul(vertices[i],vertices[j]),Q(1,16)))
           for i,j in combinations_with_replacement(range(3),2)]
    inner += [a.add(a.const(Q(1,2)),a.scale(a.power(s,2),Q(1,4))),
              a.add(a.const(Q(1,2)),a.scale(a.power(t,2),Q(1,4))),
              a.add(a.const(Q(1,2)),a.scale(a.mul(s,t),Q(-1,8))),a.const(Q(1,2))]
    core=[{}]
    for z in (x,y):
        gamma=a.mul(a.mul(z,x),y);cube=a.power(z,3)
        core += [cube,a.add(z,a.scale(cube,-1)),z]
        core += [a.mul(gamma,f) for f in inner]
        core += [a.add(z,a.scale(a.mul(gamma,f),-1)) for f in inner]
    native=[a.scale(f,Q(1,12)) for f in core]+[a.compl(x),a.compl(y),a.const(1)]
    return inner,core,native


def sum_functions(fs):
    total={}
    for f in fs:total=a.add(total,f)
    return total


def power(p,k):
    result=c.ONE
    for _ in range(k):result=result*p
    return result


def rational_determinant(matrix):
    matrix=[list(map(Q,row)) for row in matrix]
    determinant=Q(1)
    for i in range(len(matrix)):
        pivot=next((j for j in range(i,len(matrix)) if matrix[j][i]),None)
        if pivot is None:return Q(0)
        if pivot!=i:
            matrix[i],matrix[pivot]=matrix[pivot],matrix[i]
            determinant=-determinant
        determinant*=matrix[i][i]
        for j in range(i+1,len(matrix)):
            factor=matrix[j][i]/matrix[i][i]
            for k in range(i,len(matrix)):matrix[j][k]-=factor*matrix[i][k]
    return determinant


def determinant_certificate(native,inner):
    """Exact triangular conjugacy, then exact block-triangular factors."""
    dh,zh,dg,zg=[c.Poly.variable(i) for i in range(4)]
    vertices=((0,0),(2,0),(0,2))
    B=[]
    for i,j in combinations_with_replacement(range(3),2):
        p,q=vertices[i];pp,qq=vertices[j]
        B.append([Q(1),Q(p+pp,2),Q(q+qq,2),Q(p*pp),Q(p*qq+q*pp,2),Q(q*qq)])
    assert rational_determinant(B)==32
    U=[[c.ZERO for _ in range(6)] for _ in range(6)]
    for i,v in enumerate((c.ONE,dh,dg,dh*dh,dh*dg,dg*dg)):U[i][i]=v
    U[0][1]=zh;U[0][2]=zg
    U[0][3]=zh*zh;U[1][3]=2*zh*dh
    U[0][4]=zh*zg;U[1][4]=dh*zg;U[2][4]=zh*dg
    U[0][5]=zg*zg;U[2][5]=2*zg*dg
    for i in range(6):
        for j in range(6):
            lhs=sum((c.Poly.of(p)*B[k][j] for k,p in inner.transitions['t'][i].items()),c.ZERO)
            rhs=sum((B[i][k]*U[k][j] for k in range(6)),c.ZERO)
            assert lhs==rhs
    # The first six and last four H states are invariant blocks; ordinary
    # non-tile matrices are diagonal/triangular as specified by their clocks.
    for letter,rows in inner.transitions.items():
        assert all(all((j<6)==(i<6) for j in row) for i,row in enumerate(rows))
        assert all(all(j>=i for j in rows[i]) for i in range(6,10))
        if letter!='t':
            assert all(rows[i]=={i:Q(1)} for i in range(6))
        else:assert all(rows[i]=={i:Q(1)} for i in range(6,10))
    blocks=[[0]]
    for base in (1,24):blocks += [[base+2],[base],[base+1],list(range(base+3,base+13)),list(range(base+13,base+23))]
    blocks += [[49],[47],[48]]
    block_index={i:k for k,block in enumerate(blocks) for i in block}
    dets={}
    for letter in c.ALPHABET:
        rows=native.transitions[letter]
        assert all(all(block_index[j]<=block_index[i] for j in row) for i,row in enumerate(rows))
        detH=power(dh*dg,4) if letter=='t' else c.Poly.of(Q(1,8) if letter in 'ab' else 1)
        if letter!='t':
            assert c.Poly.of(Q(1,8) if letter in 'ab' else 1)==c.Poly.of(
                inner.transitions[letter][6].get(6,0)*inner.transitions[letter][7].get(7,0)*
                inner.transitions[letter][8].get(8,0)*inner.transitions[letter][9].get(9,0))
        rx=Q(1,2) if letter=='A' else Q(1)
        ry=Q(1,2) if letter=='B' else Q(1)
        det=c.ONE
        for block in blocks:
            if len(block)==1:det=det*c.Poly.of(rows[block[0]].get(block[0],0))
            else:
                group=0 if block[0]<24 else 1;rho=rx if group==0 else ry;gamma=rho*rx*ry
                for i,state in enumerate(block):
                    actual={j-block[0]:p for j,p in rows[state].items() if j in block}
                    expected={j:gamma*p for j,p in inner.transitions[letter][i].items()}
                    assert actual==expected
                det=det*(gamma**10)*detH
        expected=power(dh*dg,16) if letter=='t' else c.Poly.of(Q(1,2**(12 if letter in 'ab' else 68)))
        assert det==expected
        dets[letter]=det.as_json()
    return {'moment_change_of_basis_determinant':'32',
            'symmetric_square_triangular_conjugacy_verified':True,
            'native_block_triangular_structure_verified':True,
            'ordinary_determinants':dets}


def serialize(machine):
    # Deliberately iterate actual transition keys, including the special S,C.
    return {
      'initial':[[i,str(p)] for i,p in sorted(machine.initial.items())],
      'readout':[str(r) for r in machine.readout],
      'transitions':{letter:[[[j,c.Poly.of(p).as_json()] for j,p in sorted(row.items())]
                      for row in rows] for letter,rows in machine.transitions.items()}}


def main():
    parameters={'t':tuple(c.Poly.variable(i) for i in range(4))}
    native,core,ap,am,names=n.build_native(parameters)
    inner=n.build_inner(parameters)
    ifs,cfs,nfs=observations()
    a.verify_semantics(inner,ifs)
    a.verify_semantics(core,cfs)
    a.verify_semantics(native,nfs)
    s,t,x,y,Z,U,V=[a.var(v) for v in a.VARIABLES]
    inner_c=a.scale(a.add(a.add(a.add(a.power(s,2),a.scale(a.mul(s,t),-1)),a.power(t,2)),
                      a.power(a.add(Z,a.scale(V,-1)),2)),Q(1,16))
    assert a.initial_function(inner.initial,ifs)==a.scale(a.add(a.const(1),inner_c),Q(1,2))
    expected_plus=a.scale(a.add(a.add(a.power(x,3),a.power(y,3)),
            a.mul(a.add(a.const(1),inner_c),a.add(a.mul(a.power(x,2),y),a.mul(x,a.power(y,2))))),Q(1,8))
    assert a.initial_function(ap,cfs)==expected_plus
    assert a.add(a.initial_function(ap,cfs),a.initial_function(am,cfs))==a.scale(a.add(x,y),Q(1,2))
    assert sum_functions(cfs)==a.scale(a.add(x,y),12)
    assert sum_functions(nfs)==a.const(3)
    assert len(native.initial)==len(native.readout)==50
    assert all(p==Q(1,50) for p in native.initial.values())
    assert all(0<=r<=1 for r in native.readout)
    for letter in c.ALPHABET:
        for i,row in enumerate(native.transitions[letter]):
            assert sum((c.Poly.of(p) for p in row.values()),c.ZERO)==c.ONE
            assert all((j<47)==(i<47) for j in row)
    for i,row in enumerate(native.transitions['S']):
        target=am if i<47 else ap;den=47 if i<47 else 3
        assert row=={j:p/den for j,p in target.items()}
        assert sum(row.values())==Q(1,den)
        assert all(j<47 for j in row)
    for i,row in enumerate(native.transitions['C']):
        assert row==({49:native.readout[i]} if native.readout[i] else {})
    assert Q(47,50)*Q(1,47)==Q(3,50)*Q(1,3)==Q(1,50)
    # Positivity of the affine 3-state kernel on the entire enclosing box.
    # Each row entry is affine in the four parameters, so its extrema lie
    # at these corners; all symmetric-square entries are sums of products.
    minimum=Q(1)
    for dh,zh,dg,zg in product((Q(0),Q(1,8)),(Q(0),Q(5,7)),
                              (Q(0),Q(1,8)),(Q(0),Q(5,7))):
        for p,q in ((0,0),(2,0),(0,2)):
            u=(zh+dh*p)/2;v=(zg+dg*q)/2
            row=(1-u-v,u,v)
            assert min(row)>=0 and sum(row)==1
            minimum=min(minimum,min(row))
    # The source uses only rational operations, independent tensor products,
    # mixtures, and the nonnegative differences rho-gamma and rho-rho^3.
    for rx,ry in ((Q(1),Q(1)),(Q(1,2),Q(1)),(Q(1),Q(1,2))):
        for rho in (rx,ry):assert 0<=rho*rx*ry<=rho<=1 and rho**3<=rho
    determinants=determinant_certificate(native,inner)
    start_minor=(native.transitions['S'][0].get(0,0)*native.transitions['S'][47].get(2,0)
                 -native.transitions['S'][0].get(2,0)*native.transitions['S'][47].get(0,0))
    assert start_minor==Q(-1,4512)
    assert native.transitions['C'][49]=={49:Q(1)}
    source=Path(n.__file__).read_bytes()
    report={
      'native_states':50,'core_states':47,'calibration_states':3,'selector_states':0,
      'source_sha256':hashlib.sha256(source).hexdigest(),
      'parameter_order':['dh','zh','dg','zg'],
      'parameter_box':['0<=dh<=1/8','0<=zh<=5/7','0<=dg<=1/8','0<=zg<=5/7'],
      'strict_non_erasing_condition':'dh>0 and dg>0, with tile values from nonempty {2,5} blocks',
      'continuation_variables':a.VARIABLES,
      'inner_state_count':10,'core_profile_sum':'12*(x+y)',
      'core_finish_scale':'1/12','native_profile_sum':'3',
      'uniform_prior':'1/50','finish_before_start_likelihood':'3/50',
      'first_start_survival_likelihood':'1/25','first_start_group_posterior':'(1/2,1/2)',
      'start_then_word_then_finish_likelihood':'(x+y)/1200',
      'all_ordinary_continuation_identities_verified':True,
      'initial_likelihood_formula_verified':True,
      'affine_simplex_positivity_over_parameter_box_verified':True,
      'ordinary_closed_blocks':[list(range(47)),list(range(47,50))],
      'start_rows_constant_within_blocks_verified':True,
      'start_image_in_core_verified':True,
      'finish_common_target':49,
      'ordinary_invertibility_certificate':determinants,
      'start_rank':2,'start_nonzero_minor':{'rows':[0,47],'columns':[0,2],'determinant':str(start_minor)},
      'finish_rank':1,
      'special_start_and_finish_matrices_verified':True,
      'full_matrix_alphabet':list(native.transitions),
      'state_names':names,
      'alpha_plus':[[j,str(p)] for j,p in sorted(ap.items())],
      'alpha_minus':[[j,str(p)] for j,p in sorted(am.items())],
      'native_machine':serialize(native)}
    assert set(report['native_machine']['transitions'])==set('abABtSC')
    output=json.dumps(report,sort_keys=True,indent=2)+'\n'
    target=Path(__file__).with_name('native_50_certificate.json');target.write_text(output)
    print(json.dumps({k:report[k] for k in ('native_states','core_states','calibration_states',
        'selector_states','native_profile_sum','all_ordinary_continuation_identities_verified',
        'special_start_and_finish_matrices_verified','full_matrix_alphabet')},indent=2))
    print('certificate_sha256:',hashlib.sha256(output.encode()).hexdigest())
    print('certificate:',target)


if __name__=='__main__':main()
