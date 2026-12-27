"""Finite exact certificate for the hidden-first-alphabet cycle gadget.
Authors: Jason Gray and Nick Etz, Eidetic Arithmetic research programme.
No MILP or floating point. This checks finite examples, not all n.
"""
from itertools import product, combinations
from functools import lru_cache
from fractions import Fraction
from math import comb

def independent_number(output_sets):
    # maximum clique in compatibility graph, using exact bit masks.
    k=len(output_sets)
    adj=[sum(1<<j for j,y in enumerate(output_sets) if i!=j and not x&y)
         for i,x in enumerate(output_sets)]
    best=0
    def visit(P,size):
        nonlocal best
        if size+P.bit_count()<=best:
            return
        verts=[]; bounds=[]; R=P; c=0
        while R:
            c+=1; Q=R
            while Q:
                v=Q&-Q; j=v.bit_length()-1
                verts.append(j); bounds.append(c)
                R&=~v; Q&=~v; Q&=~adj[j]
        for a in range(len(verts)-1,-1,-1):
            if size+bounds[a]<=best: return
            j=verts[a]; v=1<<j
            R=P&adj[j]
            if R: visit(R,size+1)
            elif size+1>best: best=size+1
            P&=~v
    visit((1<<k)-1,0)
    return best

@lru_cache(None)
def beta(r,n,A):
    A=tuple(A)
    return independent_number([
        frozenset(tuple((v[i]+a[i])%r for i in range(n)) for a in A)
        for v in product(range(r), repeat=n)])
def full(r,n):
    return beta(r,n,tuple(product(range(2),repeat=n)))
def finite(r,n,L):
    inputs=list(product(range(2),repeat=n))
    alphas=[full(r,k) for k in range(n+1)]
    expected=2**n*sum(comb(n,s)*L**(n-s)*alphas[s] for s in range(n+1))
    best=0; tested=0
    for m in range(1,1<<len(inputs)):
        A=[a for i,a in enumerate(inputs) if m>>i&1]
        val=0
        for s in range(n+1):
            for S in combinations(range(n),s):
                projected=tuple(sorted(set(tuple(a[i] for i in S) for a in A)))
                val+=L**(n-s)*beta(r,s,projected)
        best=max(best,len(A)*val);tested+=1
    assert best==expected
    print('cycle',r,'block',n,'alpha list',alphas,'all',tested,'first codebooks; maximum',best)
# exact threshold checks for cycles C5 and C7
finite(5,2,8)
finite(7,2,11)
# Nonlinear first codebook breaks the earlier revealed-coordinate projection bound.
A=((0,0,0),(0,1,0),(1,0,0),(1,1,1))
for r,want in ((3,4),(5,26)):
    b=beta(r,3,A)
    assert b==want
    assert b>r*full(r,2)
    print('nonlinear projection obstruction',r,b,'>',r*full(r,2))
# Arithmetic step of the all-block induction; threshold L=2r-alpha.
count=0
for q in range(2,6):
  for r in range(1,9):
    for a in range(1,r+1):
      L=q*r-a
      for d in range(1,8):
        for hn in range(a*d,r*d+1):
          h=Fraction(hn,d)
          for tden in range(1,8):
            for tnum in range(tden+1):
              t=Fraction(tnum,tden)
              bound=min(q*r,(q-1+t)*h/t) if t else q*r
              assert (q-1+t)*L+bound<=q*(L+h)
              count+=1
print('exact rational induction inequalities',count)
