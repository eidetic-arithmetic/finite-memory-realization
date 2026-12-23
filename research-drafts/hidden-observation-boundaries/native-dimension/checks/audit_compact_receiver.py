"""Independent universal audit of the compact reversed-marker construction.

Usage: python audit_compact_receiver.py [path/to/compact_receiver.py]
Requires only the standard library and certify_symmetry_quotient.py.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path
import hashlib,json,sys,types
import certify_symmetry_quotient as c


VARIABLES=['s','t','x','y','Z','U','V']
E0=(0,)*len(VARIABLES)


def const(x):
    p=c.Poly.of(x)
    return {E0:p} if p else {}


def var(name):
    return {tuple(int(v==name) for v in VARIABLES):c.ONE}


def add(f,g):
    out=f.copy()
    for e,a in g.items():
        out[e]=out.get(e,c.ZERO)+a
        if not out[e]:del out[e]
    return out


def scale(f,k):
    k=c.Poly.of(k)
    return {e:a*k for e,a in f.items() if a*k}


def mul(f,g):
    out={}
    for e,a in f.items():
        for ee,b in g.items():
            k=tuple(u+v for u,v in zip(e,ee))
            out[k]=out.get(k,c.ZERO)+a*b
            if not out[k]:del out[k]
    return out


def power(f,n):
    out=const(1)
    for _ in range(n):out=mul(out,f)
    return out


def compl(f):
    return add(const(1),scale(f,-1))


def observations():
    s,t,x,y,Z,U,V=[var(v) for v in VARIABLES]
    vertices=[Z,add(Z,scale(U,2)),add(Z,scale(V,-2))]
    shift=[add(const(Q(1,2)),scale(mul(vertices[i],vertices[j]),Q(1,16)))
           for i,j in combinations_with_replacement(range(3),2)]
    shift.extend([add(const(Q(1,2)),scale(power(s,2),Q(1,4))),
                  add(const(Q(1,2)),scale(power(t,2),Q(1,4))),
                  add(const(Q(1,2)),scale(mul(s,t),Q(-1,8))),const(Q(1,2))])
    common=[mul(f,g) for f in [mul(x,y),{},{},{}] for g in shift]
    plus,minus=[],[]
    for z in (x,y):
        decision=[power(z,2),{},{},{}]+common+[{}]
        plus.extend([mul(f,g) for f in [z,{}] for g in decision])
        minus.extend([mul(f,compl(g)) for f in [z,{}] for g in decision])
    return plus,minus


def prefixed(f,letter):
    imgs=[var(v) for v in VARIABLES]
    if letter=='t':
        dh,zh,dg,zg=[c.Poly.variable(i) for i in range(4)]
        imgs[4]=add(imgs[4],add(scale(imgs[5],zh),scale(imgs[6],-zg)))
        imgs[5]=scale(imgs[5],dh);imgs[6]=scale(imgs[6],dg)
    else:
        k={'a':0,'b':1,'A':2,'B':3}[letter];imgs[k]=scale(imgs[k],Q(1,2))
    out={}
    for e,a in f.items():
        term=const(a)
        for g,n in zip(imgs,e):term=mul(term,power(g,n))
        out=add(out,term)
    return out


def verify_semantics(machine,fs):
    assert len(fs)==len(machine.readout)
    for i,f in enumerate(fs):
        # Empty continuation has s=t=x=y=U=V=1, Z=0.
        assert sum((a for e,a in f.items() if not e[4]),c.ZERO)==c.Poly.of(machine.readout[i])
        for letter in c.ALPHABET:
            actual={}
            for j,p in machine.transitions[letter][i].items():
                actual=add(actual,scale(fs[j],p))
            assert actual==prefixed(f,letter),(i,letter)


def initial_function(initial,fs):
    out={}
    for i,p in initial.items():out=add(out,scale(fs[i],p))
    return out


def main():
    source=Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('compact_receiver.py'))
    raw=source.read_bytes();module=types.ModuleType('compact_receiver_audit')
    sys.modules[module.__name__]=module
    exec(compile(raw,str(source),'exec'),module.__dict__)
    module.ALPHABET='abABt'
    def formal_affine_pair(h,g):
        dh,zh,dg,zg=[c.Poly.variable(i) for i in range(4)]
        rows=[]
        for p,q in ((0,0),(2,0),(0,2)):
            u=(zh+dh*p)*Q(1,2);v=(zg+dg*q)*Q(1,2)
            rows.append([(0,c.ONE-u-v),(1,u),(2,v)])
        return module.Machine({0:Q(1,2),2:Q(1,2)},
            {a:rows if a=='t' else [[(i,c.ONE)] for i in range(3)] for a in module.ALPHABET},
            [Q(0),Q(2),Q(-2)])
    module.affine_pair=formal_affine_pair
    plus,minus=module.gadgets(None,None)
    four=module.mixture([(Q(1,4),m) for m in
          (plus,minus,module.complement(plus),module.complement(minus))])
    source_machine=c.Machine(four.initial,
        {a:[{j:c.Poly.of(p) for j,p in row} for row in rows]
         for a,rows in four.transitions.items()},four.readout,[])
    pfs,mfs=observations();fs=pfs+mfs+list(map(compl,pfs))+list(map(compl,mfs))
    verify_semantics(source_machine,fs)
    s,t,x,y,Z,U,V=[var(v) for v in VARIABLES]
    inner=scale(add(add(add(power(s,2),scale(mul(s,t),-1)),power(t,2)),
                    power(add(Z,scale(V,-1)),2)),Q(1,16))
    expected_plus=scale(add(add(power(x,3),power(y,3)),
        mul(add(const(1),inner),add(mul(power(x,2),y),mul(x,power(y,2))))),Q(1,8))
    p_actual=initial_function(plus.initial,pfs)
    m_actual=initial_function(minus.initial,mfs)
    assert p_actual==expected_plus
    assert add(p_actual,m_actual)==scale(add(x,y),Q(1,2))
    part,trace=c.bisimulation(source_machine)
    q=c.quotient(source_machine,part)
    assert len(q.readout)==94 and trace==[7,94,94]
    blocks=c.classes(part)
    assert all(all(fs[i]==fs[b[0]] for i in b) for b in blocks)
    n=len(plus.readout);assert n==180
    comp=list(range(2*n,4*n))+list(range(2*n))
    inv=[part[comp[b[0]]] for b in blocks]
    for i,b in enumerate(blocks):
        assert all(part[comp[j]]==inv[i] for j in b)
        assert inv[inv[i]]==i and inv[i]!=i
        assert q.readout[i]+q.readout[inv[i]]==1
        for a in c.ALPHABET:
            assert {inv[j]:p for j,p in q.transitions[a][i].items()}==q.transitions[a][inv[i]]
    sinks=[i for i,r in enumerate(q.readout) if r==1
           and all(q.transitions[a][i]=={i:c.ONE} for a in c.ALPHABET)]
    assert sinks
    starts=[]
    for offset,m in ((0,plus),(n,minus)):
        row={}
        for i,p in m.initial.items():row[part[offset+i]]=row.get(part[offset+i],Q(0))+p
        assert sum(row.values())==1
        starts.append([[j,str(p)] for j,p in sorted(row.items())])
    report={'source_sha256':hashlib.sha256(raw).hexdigest(),
            'source_raw_states':len(source_machine.readout),'universal_partition_sizes':trace,
            'native_states':len(q.readout)+2,'parameter_order':['dh','zh','dg','zg'],
            'native_validity_domain':'Nonerasing {2,5} base-eight blocks: 0<d<=1/8, 0<=z<=5/7; then simplex maps stay inside p>=0,q>=0,p+q<=2.',
            'continuation_variables':VARIABLES,
            'semantics':'Z is the difference of the two reversed-word fractions from zero; U,V are 8^{-encoded lengths}. All 720 original-state continuation identities verified symbolically for all letters.',
            'initialized_likelihoods_verified':True,'original_to_quotient':part,
            'complement_involution':inv,'accepting_absorber':sinks[0],
            'selector_initial_laws':starts,'quotient':c.json_machine(q)}
    out=json.dumps(report,sort_keys=True,indent=2)+'\n'
    target=Path(__file__).with_name('compact_audit_certificate.json');target.write_text(out)
    print(json.dumps({k:report[k] for k in ('source_sha256','source_raw_states','universal_partition_sizes','native_states','initialized_likelihoods_verified')},indent=2))
    print('certificate_sha256:',hashlib.sha256(out.encode()).hexdigest())
    print('certificate:',target)


if __name__=='__main__':main()
