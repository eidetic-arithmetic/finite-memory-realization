"""Independent full 50-state native-plant certificate, including S and C.

Run: python audit_fifty_native.py [path/to/compact_receiver.py]
Only the standard library and the two companion audit modules are used.
"""
from fractions import Fraction as Q
from pathlib import Path
import hashlib,json,sys,types
import certify_symmetry_quotient as c
import audit_compact_receiver as audit


def matmul(left,right):
    out=[]
    for row in left:
        d={}
        for j,p in row.items():
            for k,q in right[j].items():c.sparse_add(d,k,p*q)
        out.append(d)
    return out


def main():
    source=Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('compact_receiver.py'))
    raw=source.read_bytes();m=types.ModuleType('fifty_source_audit');sys.modules[m.__name__]=m
    exec(compile(raw,str(source),'exec'),m.__dict__)
    m.ALPHABET='abABt'
    def affine(h,g):
        dh,zh,dg,zg=[c.Poly.variable(i) for i in range(4)]
        rows=[]
        for p,q in ((0,0),(2,0),(0,2)):
            u=(zh+dh*p)*Q(1,2);v=(zg+dg*q)*Q(1,2)
            rows.append([(0,c.ONE-u-v),(1,u),(2,v)])
        return m.Machine({0:Q(1,2),2:Q(1,2)},
                         {a:rows if a=='t' else [[(i,c.ONE)] for i in range(3)] for a in m.ALPHABET},
                         [Q(0),Q(2),Q(-2)])
    m.affine_pair=affine
    plus,minus=m.gadgets(None,None)
    pair=m.mixture([(Q(1,2),plus),(Q(1,2),minus)])
    original=c.Machine(pair.initial,{a:[{j:c.Poly.of(p) for j,p in row} for row in rr]
                                     for a,rr in pair.transitions.items()},pair.readout,[])
    pfs,mfs=audit.observations();fs=pfs+mfs
    audit.verify_semantics(original,fs)
    part,trace=c.bisimulation(original);core=c.quotient(original,part)
    assert len(core.readout)==47 and trace==[7,47,47]
    blocks=c.classes(part)
    qfs=[fs[b[0]] for b in blocks]
    assert all(all(fs[i]==fs[b[0]] for i in b) for b in blocks)
    x,y=audit.var('x'),audit.var('y')
    total={}
    for f in qfs:total=audit.add(total,f)
    assert total==audit.scale(audit.add(x,y),12)
    starts=[]
    for offset,old in ((0,plus),(len(plus.readout),minus)):
        d={}
        for i,p in old.initial.items():d[part[offset+i]]=d.get(part[offset+i],Q(0))+p
        assert sum(d.values())==1
        starts.append(d)
    alpha_plus,alpha_minus=starts
    A=47;B=3;N=A+B;bx,by,h=47,48,49
    ordinary={}
    for letter,rr in core.transitions.items():
        ordinary[letter]=rr+[
            {bx:c.Poly.of(Q(1,2)),h:c.Poly.of(Q(1,2))} if letter=='A' else {bx:c.ONE},
            {by:c.Poly.of(Q(1,2)),h:c.Poly.of(Q(1,2))} if letter=='B' else {by:c.ONE},
            {h:c.ONE}]
    readout=[r/12 for r in core.readout]+[Q(0),Q(0),Q(1)]
    fullfs=[audit.scale(f,Q(1,12)) for f in qfs]+[audit.compl(x),audit.compl(y),audit.const(1)]
    plant=c.Machine({i:Q(1,N) for i in range(N)},ordinary,readout,[])
    audit.verify_semantics(plant,fullfs)
    total={}
    for f in fullfs:total=audit.add(total,f)
    assert total==audit.const(3)
    S=[{j:c.Poly.of(p/A) for j,p in alpha_minus.items()} for _ in range(A)]
    S += [{j:c.Poly.of(p/B) for j,p in alpha_plus.items()} for _ in range(B)]
    C=[{h:c.Poly.of(r)} if r else {} for r in readout]
    sigma=[Q(1,A)]*A+[Q(1,B)]*B
    for letter,rows in ordinary.items():
        assert all(sum(row.values(),c.ZERO)==c.ONE for row in rows)
        assert all(all((i<A)==(j<A) for j in row) for i,row in enumerate(rows))
        # Every ordinary prefix is observationally erased by the first S.
        assert matmul(rows,S)==S
    assert all(sum(row.values(),c.ZERO)==c.Poly.of(sigma[i]) for i,row in enumerate(S))
    assert all(all(j<A for j in row) for row in S)
    assert all(0<=r<=1 for r in readout)
    assert sum(sigma,Q(0))/N==Q(1,25)
    assert sum(readout,Q(0))/N==Q(3,50)
    # S squared is rank one, so a second S erases all remaining label dependence.
    S2=[{j:c.Poly.of(sig*p/A) for j,p in alpha_minus.items()} for sig in sigma]
    assert matmul(S,S)==S2
    # C is explicitly rank one and ordinary controls fix its target.
    assert all(row==({h:c.Poly.of(readout[i])} if readout[i] else {}) for i,row in enumerate(C))
    assert all(rows[h]=={h:c.ONE} for rows in ordinary.values())
    assert readout[h]==1
    transitions=ordinary|{'S':S,'C':C}
    json_trans={a:[[[j,p.as_json()] for j,p in sorted(row.items())] for row in rows]
                for a,rows in transitions.items()}
    report={
        'source_sha256':hashlib.sha256(raw).hexdigest(),
        'native_states':N,'ordinary_core_states':A,'calibration_states':B,
        'core_partition_sizes':trace,'parameter_order':['dh','zh','dg','zg'],
        'ordinary_controls':['a','b','A','B','arbitrary tile t'],'special_controls':['S','C'],
        'native_prior':[str(Q(1,N))]*N,
        'ordinary_core_sum':'12(x+y)',
        'calibrated_total_likelihood':'3 on every ordinary word',
        'C_first_denominator':'3/50', 'S_first_denominator':'1/25',
        'first_S_plus_origin_labels':[47,48,49],
        'first_S_minus_origin_labels':list(range(47)),
        'first_S_group_probability':'1/2 each; uniform within each origin group',
        'after_S_then_C':'Each calibration-origin label has probability F/3; each core-origin label has probability (1-F)/47.',
        'matrix_identities_verified':['T_a 1=1','T_a S=S','S^2=(S1) tensor (alpha_minus/47)','C=r tensor e_h','T_a fixes h'],
        'after_second_S_before_C':'Frozen half/half group law; all current states reset to common alpha_minus.',
        'after_any_C':'Frozen original-label posterior; common destination h.',
        'readout':[str(r) for r in readout],
        'alpha_plus':[[j,str(p)] for j,p in sorted(alpha_plus.items())],
        'alpha_minus':[[j,str(p)] for j,p in sorted(alpha_minus.items())],
        'transitions':json_trans}
    output=json.dumps(report,sort_keys=True,indent=2)+'\n'
    target=Path(__file__).with_name('fifty_native_audit_certificate.json');target.write_text(output)
    print(json.dumps({k:report[k] for k in ('native_states','ordinary_core_states','calibration_states','core_partition_sizes','C_first_denominator','S_first_denominator','matrix_identities_verified')},indent=2))
    print('certificate_sha256:',hashlib.sha256(output.encode()).hexdigest())
    print('certificate:',target)


if __name__=='__main__':main()
