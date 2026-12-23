"""Exact illustrative certificate for the dense three-native-state theorem.

Standard library only. Verifies the native matrices, symbolic orbit recurrences,
and a complete 27-private-state categorical stochastic receiver. The density
proof for all degrees is the Vandermonde/unique-factorization argument in the
manuscript; the finite Vandermonde panel here is an additional exact check.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from math import prod
import hashlib,json


def matmul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]


def rowmul(row,M):
    return [sum(row[i]*M[i][j] for i in range(len(row))) for j in range(len(M[0]))]


def matcol(M,col):return [sum(a*b for a,b in zip(row,col)) for row in M]


def determinant3(M):
    a,b,c=M[0];d,e,f=M[1];g,h,i=M[2]
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def sparse_rowmul(row,rows):
    out=[Q(0)]*len(row)
    for i,p in enumerate(row):
        for j,q in rows[i].items():out[j]+=p*q
    return out


def main():
    unscaled={
      'A':[[Q(1,2),Q(0),Q(0)],[Q(0),Q(1,3),Q(0)],[Q(1,2),Q(2,3),Q(1)]],
      'E':[[Q(1),Q(0),Q(1,2)],[Q(0),Q(1),Q(1,2)],[Q(0),Q(0),Q(0)]]}
    native={a:[[p/3 for p in row] for row in M] for a,M in unscaled.items()}
    prior=[Q(1,3)]*3;other=[Q(1,2),Q(1,3),Q(1,6)]
    for a,M in native.items():
        assert all(min(row)>=0 and sum(row)<=1 for row in M)
        assert all(sum(row[j] for row in M)==Q(1,3) for j in range(3))
        assert rowmul(prior,M)==[Q(1,9)]*3
    assert determinant3(native['A'])==Q(1,162)
    assert determinant3(native['E'])==0
    assert native['E'][0][0]*native['E'][1][1]-native['E'][0][1]*native['E'][1][0]==Q(1,9)
    # Columns carry affine coefficient vectors for 1,u,v.  This certifies
    # A*z(u,v)=(1/3)z(u/2,v/3) and z(1,1)=one exactly.
    Z=[[Q(0),Q(1),Q(0)],[Q(0),Q(0),Q(1)],[Q(3),Q(-1),Q(-1)]]
    substitution=[[Q(1),Q(0),Q(0)],[Q(0),Q(1,2),Q(0)],[Q(0),Q(0),Q(1,3)]]
    assert matmul(unscaled['A'],Z)==matmul(Z,substitution)
    assert matcol(Z,[Q(1),Q(1),Q(1)])==[Q(1)]*3
    # Row r(u,v)=(1/6+u/3,1/6+v/6,1/6).  Its coefficient matrix has
    # rows indexed by 1,u,v and columns by native states.
    R=[[Q(1,6),Q(1,6),Q(1,6)],[Q(1,3),Q(0),Q(0)],[Q(0),Q(1,6),Q(0)]]
    assert matmul(R,unscaled['A'])==matmul(substitution,R)
    assert rowmul([Q(1)]*3,R)==other
    assert R[0][0]/R[0][2]==1 and R[1][0]/R[0][2]==2

    states=list(product(range(3),repeat=3));index={v:i for i,v in enumerate(states)}
    private={}
    for a,B in unscaled.items():
        rows=[]
        for v in states:
            laws=[]
            for j in range(3):
                law=[sum(B[k][j] for k in range(3) if v[k]==i) for i in range(3)]
                assert sum(law)==1 and min(law)>=0
                laws.append(law)
            row={index[u]:prod(laws[j][u[j]] for j in range(3)) for u in states}
            row={i:p for i,p in row.items() if p}
            assert sum(row.values())==1
            # Exact mean-array intertwining on all nine entries.
            for j in range(3):
                for i in range(3):
                    lhs=sum(p for u,p in row.items() if states[u][j]==i)
                    rhs=sum(B[k][j] for k in range(3) if v[k]==i)
                    assert lhs==rhs
            rows.append(row)
        private[a]=rows
    readout=[[Q(v.count(i),3) for i in range(3)] for v in states]
    assert all(sum(row)==1 and min(row)>=0 for row in readout)
    initial=index[(0,1,2)]
    for word in ('','A','E','AE','EA','AAEAEA','EAAEEA','AAAAA'):
        hidden=[[Q(int(i==j)) for j in range(3)] for i in range(3)]
        dist=[Q(0)]*27;dist[initial]=1
        for a in word:
            hidden=matmul(hidden,native[a]);dist=sparse_rowmul(dist,private[a])
        likelihood=matcol(hidden,[Q(1)]*3);D=sum(prior[i]*likelihood[i] for i in range(3))
        expected=[prior[i]*likelihood[i]/D for i in range(3)]
        actual=[sum(dist[j]*readout[j][i] for j in range(27)) for i in range(3)]
        assert actual==expected
    # Exact finite panel accompanying the all-degree proof.
    exponents=[(i,j) for i in range(4) for j in range(4-i)]
    bases=[Q(1,2**i*3**j) for i,j in exponents]
    assert len(set(bases))==len(bases)
    vandermonde=prod(bases[j]-bases[i] for i in range(len(bases)) for j in range(i+1,len(bases)))
    assert vandermonde
    report={
       'native_states':3,'private_receiver_states':27,
       'native_matrices':{a:[[str(p) for p in row] for row in M] for a,M in native.items()},
       'uniform_prior':[str(p) for p in prior],
       'nonuniform_prior':[str(p) for p in other],
       'uniform_prior_eigenvalue_each_letter':'1/3',
       'finite_denominator_direction_set':[[str(p) for p in prior]],
       'native_A_determinant':'1/162','native_E_rank':2,'native_E_nonzero_minor':'1/9',
       'likelihood_orbit_inductive_polynomial_identity_verified':True,
       'nonuniform_prior_orbit_inductive_polynomial_identity_verified':True,
       'nonuniform_prior_projective_ratio':'1+2*2^(-n)',
       'density_proof':'For every finite polynomial, bases 2^(-i)*3^(-j) are pairwise distinct by unique factorization; Vandermonde independence forces all coefficients to vanish.',
       'finite_degree_three_vandermonde_check':{
           'monomial_exponents':exponents,'bases':[str(p) for p in bases],
           'determinant':str(vandermonde)},
       'all_private_mean_array_intertwinings_verified':True,
       'private_state_labels':[list(v) for v in states],'private_initial_state':initial,
       'private_readout':[[str(p) for p in row] for row in readout],
       'private_transitions':{a:[[[j,str(p)] for j,p in sorted(row.items())] for row in rows] for a,rows in private.items()},
       'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
       'scope':'Exact illustrative certificates, not an implementation of the general matrix-monoid closure algorithm.'}
    out=json.dumps(report,sort_keys=True,indent=2)+'\n'
    target=Path(__file__).with_name('finite_direction_example_certificate.json');target.write_text(out)
    print(json.dumps({k:report[k] for k in ('native_states','private_receiver_states','native_E_rank',
       'likelihood_orbit_inductive_polynomial_identity_verified','all_private_mean_array_intertwinings_verified')},indent=2))
    print('certificate_sha256:',hashlib.sha256(out.encode()).hexdigest())
    print('certificate:',target)


if __name__=='__main__':main()
