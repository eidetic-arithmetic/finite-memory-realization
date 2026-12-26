"""Finite rational controls for hierarchy.md and uniform.md.
Run with Python 3. No external dependencies.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random

c, q = Q(1,16), Q(1,2)
I = range(3)


def diagonal(x, y):
    return [[x[i]*y[j] for j in I] for i in I]


def choi(x, reverse=False, signed=True):
    sign = -1 if signed else 1
    j = 1 if reverse else -1
    return [[x[a]**2+x[(a+j)%3]**2 if a==b else sign*x[a]*x[b]
             for b in I] for a in I]


def hadamard(A,B,f=1):
    return [[f*A[i][j]*B[i][j] for j in I] for i in I]


def total(A):
    return sum(map(sum,A))


def tr(A):
    return sum(A[i][i] for i in I)


def F(x):
    n = len(x)
    d = [prod(y[i] for y in x) for i in I]
    E = [sum((x[a][i-1]*prod(x[h][i] for h in range(n) if h!=a))**2
             for i in I) for a in range(n)]
    B = sum(v*v for v in d)-2*sum(a*b for a,b in combinations(d,2))
    return (B+E[0])*c**(n-2)+c*sum(E[1:])


def first_pass(x):
    n = len(x)
    A = [[e/3 for e in row] for row in choi(x[0])]
    U = [[e/3 for e in row] for row in choi(x[0],signed=False)]
    C = [c*v*v/3 for v in x[0]]
    B = [0,0,0]
    budget = Q(2,3)
    for h in range(1,n):
        assert tr(A)==tr(U)<=budget
        assert budget + sum(C)+sum(B)<=1
        y=x[h]
        Y = diagonal(y,y)
        P = [B[i]*y[i]**2 + C[i]*y[i-1]**2 for i in I]
        if h<n-1:
            A=hadamard(A,Y,c)
            U=hadamard(U,Y,c)
            B=P
            C=[C[i]*y[i]**2 for i in I]
            budget*=c
        else:
            ordinary=(total(hadamard(A,Y))+sum(P))/96
            H=2*tr(hadamard(U,Y))-total(hadamard(U,Y))
            high=(H+budget+sum(P))/96
            assert high-ordinary==c**(n-2)/144
            return ordinary


def selected_pass(x,a):
    n=len(x)
    Z=[[Q(1)]*3 for _ in I]
    L=[Q(1)]*3
    P=[[Q(0)]*3 for _ in I]
    for h,y in enumerate(x):
        scale=c if h>=2 else 1
        Z=hadamard(Z, choi(y, reverse=n==2 and h==1) if h==a else diagonal(y,y), scale)
        fire=(h==0 and a!=0, h>=1 and (n==2 or h!=a), h>=1 and h==a)
        P=[[(y[i]**2*P[t][i]+fire[t]*y[i-1]**2*L[i])*(scale if t==0 else 1)
           for i in I] for t in I]
        L=[L[i]*y[i]**2 for i in I]
    W=total(Z)+c*sum(P[1])
    if n>=3:
        W+=sum(P[0])+c*(1-c**(n-3))*sum(P[2])
    return W


def complements(n):
    diag=[(i,)*n for i in I]
    extra=[tuple((i-(r==h))%3 for r in range(n)) for h in range(n) for i in I]
    support=diag+extra
    assert len(set(support))==3*n+3
    for i,j in combinations(I,2):
        good=[]
        for a,b in combinations(support,2):
            if all({a[r],b[r]}=={i,j} for r in range(n)):
                good.append((a,b))
        assert len(good)==1+(n==2)


def compensation():
    for m in range(2,21):
        t=q**(m-1)
        for j in range(1,m):
            u=q**(m-j)
            for n in range(2,j+1):
                z=q**(j-n)
                d=(c/q**2)**(n-2)
                estimate=0
                for A,B,D in product([0,1],repeat=3):
                    reading=(1-u*A)*(1-u*B)/4-D*Q(1,36)
                    assert reading>=0
                    estimate+=reading*(z if A else 1-z)*(z if B else 1-z)*(d if D else 1-d)
                assert estimate*q**(2*(n-1)) == (q**(n-1)-t)**2/4-c**(n-2)/144


if __name__=="__main__":
    rng=Random(20261226)
    for n in range(2,13):
        complements(n)
        for it in range(8):
            x=[[Q(rng.randrange(-9,10),18) for _ in I] for _ in range(n)]
            f=F(x)
            assert 0<=f<=1
            assert first_pass(x)==f/288
            for a in range(n):
                assert selected_pass(x,a)==f
    compensation()
    print("Directed complements n=2..12, 88 switch paths, 616 selections and Bernoulli readings m=2..20 passed exactly.")
