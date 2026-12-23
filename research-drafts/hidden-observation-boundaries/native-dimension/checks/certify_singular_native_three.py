"""Exact native-three cusp example with finite receiver and infinite R.

The finite identities certify the displayed conjugations, positivity,
five-dimensional signed representation, and invariant five-vertex polytope.
The companion TeX proof derives the all-word and Zariski-closure conclusions.
Only Python's standard library is required.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import hashlib
import json


def mm(A, B):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*B)] for row in A]


def tr(A):
    return list(map(list, zip(*A)))


def inverse(A):
    n = len(A)
    W = [[Q(x) for x in row]+[Q(i == j) for j in range(n)]
         for i, row in enumerate(A)]
    for j in range(n):
        k = next(k for k in range(j, n) if W[k][j])
        W[j], W[k] = W[k], W[j]
        z = W[j][j]
        W[j] = [x/z for x in W[j]]
        for i in range(n):
            if i != j:
                z = W[i][j]
                W[i] = [x-z*y for x, y in zip(W[i], W[j])]
    return [row[n:] for row in W]


def diag(d):
    return [[Q(x if i == j else 0) for j in range(len(d))]
            for i, x in enumerate(d)]


def stringify(A):
    if isinstance(A, Q):
        return str(A)
    if isinstance(A, list):
        return [stringify(x) for x in A]
    if isinstance(A, dict):
        return {k:stringify(v) for k,v in A.items()}
    return A


def main():
    a = eps = Q(1,16)
    lam = eps*a*a
    P = [[Q(1,8), Q(3,4), Q(1,8)],
         [Q(-1,8), Q(1), Q(1,8)],
         [Q(0), Q(5,4), Q(-1,4)]]
    Pinv = inverse(P)
    D = diag([4,8,1])
    K = [[Q(0)]*3, [a,Q(1),Q(0)], [-eps,Q(0),lam]]
    unscaled = {'A':mm(mm(P,D),Pinv), 'B':mm(mm(P,K),Pinv)}
    native = {s:[[x/(10 if s=='A' else 2) for x in row] for row in M]
              for s,M in unscaled.items()}
    assert all(sum(row)==1 for row in P)
    assert mm([[Q(1,3)]*3],P)==[[0,1,0]]
    assert all(all(x>0 for x in row) and 0<sum(row)<1
               for M in native.values() for row in M)
    # Projective feature vector is (1,z,z^2,z^3,0) on the cusp,
    # and (1,0,0,0,rho) on the line.
    LA = diag([1,Q(1,2),Q(1,4),Q(1,8),Q(1,8)])
    LB = [[Q(0)]*5 for _ in range(5)]
    LB[0][0]=1
    LB[4][1]=-eps
    LB[4][2]=eps*a
    LB[4][4]=lam
    L = {'A':LA,'B':LB}
    vertices = [[Q(1),Q(k,3),Q(k*(k-1),6),Q(k*(k-1)*(k-2),6),Q(0)]
                for k in range(4)]
    vertices.append([Q(1),Q(0),Q(0),Q(0),-eps])
    V=tr(vertices)
    assert inverse(V)
    TA=[[Q(0)]*5 for _ in range(5)]
    TB=[[Q(0)]*5 for _ in range(5)]
    for k in range(4):
        for j in range(k+1):
            TA[k][j]=Q(comb(k,j),2**k)
        b=Q(k,3)-a*Q(k*(k-1),6)
        TB[k][0]=1-b
        TB[k][4]=b
    TA[4][0],TA[4][4]=Q(7,8),Q(1,8)
    TB[4][0],TB[4][4]=1-lam,lam
    stochastic={'A':TA,'B':TB}
    for s in L:
        assert all(all(x>=0 for x in row) and sum(row)==1 for row in stochastic[s])
        assert mm(L[s],V)==mm(V,tr(stochastic[s]))
    # The categorical output evaluated at every polytope vertex.
    R=[[P[i][1]/3,P[i][0]/3,Q(0),P[i][2]/3,P[i][2]/3]
       for i in range(3)]
    outputs=tr(mm(R,V))
    assert all(all(x>=0 for x in row) and sum(row)==1 for row in outputs)
    assert vertices[3]==[1,1,1,1,0]
    assert outputs[3]==[Q(1,3)]*3
    # Check the rational projective identities symbolically as coefficient
    # lists in t, with coordinates X=t^2,Y=t^3,Z=1.
    cusp=[[Q(0),0,1,0],[Q(0),0,0,1],[Q(1),0,0,0]]
    imageA=mm(D,cusp)
    assert imageA==[[0,0,4,0],[0,0,0,8],[1,0,0,0]]
    imageB=mm(K,cusp)
    assert imageB==[[0,0,0,0],[0,0,a,1],[lam,0,-eps,0]]
    # K image has rho = eps(a-t)/t^2, since
    # eps(a-t)(a+t)=eps*a^2-eps*t^2.
    assert [eps*a*a,0,-eps]==[lam,0,-eps]
    assert mm(K,[[0],[1],[Q(2)]])==[[0],[1],[2*lam]]
    # Prefix B A^n has denominator row (a*4^n,8^n,0) in P-coordinates.
    assert mm([[0,1,0]],K)==[[a,1,0]]
    # Its ratio of the first two coefficients is a*2^-n, hence all distinct.
    report={
        'native_dimension':3,
        'prior':['1/3']*3,
        'a':str(a),'epsilon':str(eps),'lambda':str(lam),
        'conjugating_matrix':stringify(P),
        'native_matrices':stringify(native),
        'all_entries_strictly_positive':True,
        'all_row_sums_strictly_between_zero_and_one':True,
        'suffix_projective_closure':'P{[t^2:t^3:1]} union P{[0:Y:Z]}',
        'signed_rank_upper_bound':5,
        'signed_feature_matrices':stringify(L),
        'signed_output_rows':stringify(R),
        'invariant_polytope_vertices':stringify(vertices),
        'five_state_reversed_receiver_matrices':stringify(stochastic),
        'five_state_categorical_readout':stringify(outputs),
        'five_state_initial_state':3,
        'forward_categorical_receiver_state_bound':3**5,
        'infinite_denominator_family':'[a*4^n,8^n,0] P^-1 for prefixes B A^n',
        'scope':'Finite receiver with infinite denominator directions; no undecidability or impossibility claim.'}
    output=json.dumps(report,sort_keys=True,indent=2)+'\n'
    path=Path(__file__).with_name('singular_native_three_certificate.json')
    path.write_text(output)
    print('native dimension:',3)
    print('strictly positive substochastic matrices:',True)
    print('signed rank upper bound:',5)
    print('finite receiver state bound:',3**5)
    print('denominator directions:', 'infinite')
    print('certificate_sha256:',hashlib.sha256(output.encode()).hexdigest())
    print('certificate:',path)


if __name__=='__main__':
    main()
