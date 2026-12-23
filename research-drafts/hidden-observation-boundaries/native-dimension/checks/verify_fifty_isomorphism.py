"""Compare independent and direct 50-state constructions over Q[dh,zh,dg,zg].

Place beside compact_receiver.py, native_50_receiver.py,
certify_symmetry_quotient.py, and audit_compact_receiver.py, then run:

    python verify_fifty_isomorphism.py

An optional first argument selects a different directory holding those modules.
The comparison rebuilds both machines from their source constructions; it does
not rely on previously generated JSON or sampled tile parameters.  Only the
Python standard library is required.
"""
from fractions import Fraction as Q
from pathlib import Path
import hashlib,importlib,json,sys,types


def load_companions(directory):
    sys.path.insert(0,str(directory))
    c=importlib.import_module('certify_symmetry_quotient')
    a=importlib.import_module('audit_compact_receiver')
    n=importlib.import_module('native_50_receiver')
    for module in (c,a,n):
        assert Path(module.__file__).resolve().parent==directory.resolve()
    return c,a,n


def independent_construction(directory,c,a):
    source=directory/'compact_receiver.py'
    raw=source.read_bytes();m=types.ModuleType('isomorphism_independent_raw')
    sys.modules[m.__name__]=m
    exec(compile(raw,str(source),'exec'),m.__dict__)
    m.ALPHABET='abABt'
    def formal_affine_pair(h,g):
        dh,zh,dg,zg=[c.Poly.variable(i) for i in range(4)]
        rows=[]
        for p,q in ((0,0),(2,0),(0,2)):
            u=(zh+dh*p)*Q(1,2);v=(zg+dg*q)*Q(1,2)
            rows.append([(0,c.ONE-u-v),(1,u),(2,v)])
        return m.Machine({0:Q(1,2),2:Q(1,2)},
            {letter:rows if letter=='t' else [[(i,c.ONE)] for i in range(3)]
             for letter in m.ALPHABET},[Q(0),Q(2),Q(-2)])
    m.affine_pair=formal_affine_pair
    plus,minus=m.gadgets(None,None)
    pair=m.mixture([(Q(1,2),plus),(Q(1,2),minus)])
    original=c.Machine(pair.initial,
        {letter:[{j:c.Poly.of(p) for j,p in row} for row in rows]
         for letter,rows in pair.transitions.items()},pair.readout,[])
    pfs,mfs=a.observations();allfs=pfs+mfs
    a.verify_semantics(original,allfs)
    part,trace=c.bisimulation(original)
    core=c.quotient(original,part)
    blocks=c.classes(part)
    qfs=[allfs[block[0]] for block in blocks]
    assert len(qfs)==47 and trace==[7,47,47]
    assert all(all(allfs[i]==allfs[block[0]] for i in block) for block in blocks)
    starts=[]
    for offset,old in ((0,plus),(len(plus.readout),minus)):
        row={}
        for i,p in old.initial.items():row[part[offset+i]]=row.get(part[offset+i],Q(0))+p
        assert sum(row.values())==1
        starts.append(row)
    ap,am=starts
    bx,by,h=47,48,49
    transitions={}
    for letter,rows in core.transitions.items():
        transitions[letter]=rows+[
            {bx:c.Poly.of(Q(1,2)),h:c.Poly.of(Q(1,2))} if letter=='A' else {bx:c.ONE},
            {by:c.Poly.of(Q(1,2)),h:c.Poly.of(Q(1,2))} if letter=='B' else {by:c.ONE},
            {h:c.ONE}]
    readout=[r/12 for r in core.readout]+[Q(0),Q(0),Q(1)]
    transitions['S']=[{j:c.Poly.of(p/47) for j,p in am.items()} for _ in range(47)]
    transitions['S'] += [{j:c.Poly.of(p/3) for j,p in ap.items()} for _ in range(3)]
    transitions['C']=[{h:c.Poly.of(r)} if r else {} for r in readout]
    native=c.Machine({i:Q(1,50) for i in range(50)},transitions,readout,[])
    x,y=a.var('x'),a.var('y')
    nfs=[a.scale(f,Q(1,12)) for f in qfs]+[a.compl(x),a.compl(y),a.const(1)]
    a.verify_semantics(native,nfs)
    return native,ap,am,nfs,trace,hashlib.sha256(raw).hexdigest()


def direct_profiles(a):
    from itertools import combinations_with_replacement
    s,t,x,y,Z,U,V=[a.var(name) for name in a.VARIABLES]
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
    return [a.scale(f,Q(1,12)) for f in core]+[a.compl(x),a.compl(y),a.const(1)]


def signature(f):
    return tuple(sorted(f.items()))


def det3(matrix):
    (a,b,c),(d,e,f),(g,h,i)=matrix
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def main():
    directory=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
    c,a,n=load_companions(directory)
    independent,ip,im,ifs,trace,raw_sha=independent_construction(directory,c,a)
    direct,_,dp,dm,names=n.build_native({'t':tuple(c.Poly.variable(i) for i in range(4))})
    dfs=direct_profiles(a);a.verify_semantics(direct,dfs)
    by_profile={signature(f):i for i,f in enumerate(dfs)}
    assert len(by_profile)==50
    permutation=[by_profile[signature(f)] for f in ifs]
    assert sorted(permutation)==list(range(50))
    assert set(independent.transitions)==set(direct.transitions)==set('abABtSC')
    row_count=entry_count=0
    for letter,rows in independent.transitions.items():
        for i,row in enumerate(rows):
            renamed={permutation[j]:c.Poly.of(p) for j,p in row.items() if p}
            expected={j:c.Poly.of(p) for j,p in direct.transitions[letter][permutation[i]].items() if p}
            assert renamed==expected,(letter,i)
            row_count+=1;entry_count+=len(renamed)
    assert {permutation[i]:p for i,p in independent.initial.items()}==direct.initial
    assert all(independent.readout[i]==direct.readout[permutation[i]] for i in range(50))
    assert {permutation[i]:p for i,p in ip.items()}==dp
    assert {permutation[i]:p for i,p in im.items()}==dm
    # Elementary exact rank certificates for the special letters.
    S=direct.transitions['S'];C=direct.transitions['C']
    assert all(S[i]==S[0] for i in range(47))
    assert all(S[i]==S[47] for i in range(47,50))
    start_minor=S[0].get(0,0)*S[47].get(2,0)-S[0].get(2,0)*S[47].get(0,0)
    assert start_minor==Q(-1,4512)
    assert all(set(row)<=set([49]) for row in C) and C[49].get(49)==1
    # Restricted calibration lower bound: sum of its three profiles is 3-x-y.
    words=[(Q(1),Q(1)),(Q(1,2),Q(1)),(Q(1),Q(1,2))]
    minor=[[Q(3)-x*u-y*v for u,v in words] for x,y in words]
    assert det3(minor)==Q(3,16)
    report={
        'native_states':50,'coefficient_ring':'Q[dh,zh,dg,zg]',
        'independent_source_sha256':raw_sha,
        'direct_source_sha256':hashlib.sha256(Path(n.__file__).read_bytes()).hexdigest(),
        'independent_core_partition_sizes':trace,
        'state_permutation_independent_to_direct':permutation,
        'state_names_in_direct_order':names,
        'verified_alphabet':list(independent.transitions),
        'matrix_rows_verified':row_count,'nonzero_matrix_entries_verified':entry_count,
        'uniform_initial_prior_verified':True,'finish_readout_verified':True,
        'alpha_plus_verified':True,'alpha_minus_verified':True,
        'all_matrix_entries_equal_as_formal_polynomials':True,
        'start_rank':2,'start_nonzero_minor':{'rows':[0,47],'columns':[0,2],'determinant':str(start_minor)},
        'finish_rank':1,
        'restricted_calibration_rank':3,
        'restricted_calibration_minor':{'prefixes':['','A','B'],'suffixes':['','A','B'],
            'entries':[[str(v) for v in row] for row in minor],'determinant':'3/16'},
        'calibration_scope':'Three states are necessary for a separate calibration block with aggregate 3-x-y. No global native-dimension lower bound is asserted.'}
    output=json.dumps(report,sort_keys=True,indent=2)+'\n'
    target=Path(__file__).with_name('fifty_isomorphism_certificate.json');target.write_text(output)
    print(json.dumps({k:report[k] for k in ('native_states','verified_alphabet',
        'matrix_rows_verified','nonzero_matrix_entries_verified','uniform_initial_prior_verified',
        'finish_readout_verified','alpha_plus_verified','alpha_minus_verified',
        'start_rank','finish_rank','restricted_calibration_rank')},indent=2))
    print('state_permutation:',permutation)
    print('certificate_sha256:',hashlib.sha256(output.encode()).hexdigest())
    print('certificate:',target)


if __name__=='__main__':main()
