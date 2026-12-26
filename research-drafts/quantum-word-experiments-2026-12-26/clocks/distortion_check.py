"""Exact finite checks of distortion.tex. Run python3 -B distortion_check.py.

These do not address the Sobolev and measurable-selection arguments.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(4729)
M = 16
N = 4+6*M
H = 217*(12*N**2)*(3*(2+4*M)**2)


def add(x,y):
    return [a+b for a,b in zip(x,y,strict=True)]


def sub(x,y):
    return [a-b for a,b in zip(x,y,strict=True)]


def scale(r,x):
    return [r*a for a in x]


def matvec(A,z):
    assert len(A) == 3*M and len(z) == M
    return [sum(A[M*i+j]*z[j] for j in range(M)) for i in range(3)]


def vec(n, d=31):
    return [Q(rng.randint(-8, 8),d) for _ in range(n)]


def sq(x):
    return sum(u*u for u in x)


def packet():
    return vec(3), vec(M), vec(3*M)


def check_shares():
    for _ in range(100):
        x0,z0,a0 = packet()
        x1,z1,a1 = packet()
        R = sub(a1,a0)
        w = add(x0,matvec(R,z0))
        u = sub(add(x1,matvec(R,z1)),w)
        rs = rng.sample(range(17),2)
        errors = Q(0)
        observed = []
        for r in rs:
            x,z,a = packet()
            xp,zp,ap = packet()
            if rng.randrange(2):
                xp,zp,ap = x,z,a
            D = sub(sub(add(x,matvec(R,z)),w),scale(r,u))
            B = sub(sub(a,a0),scale(r,R))
            e = (D,B,sub(xp,x),sub(zp,z),sub(ap,a))
            errors += sum(sq(t) for t in e)
            observed.append(((xp,zp,ap),e))
        (p,e),(q,f) = observed
        den = Q(1,rs[1]-rs[0])
        Rp = scale(den,sub(q[2],p[2]))
        dy = scale(den,add(sub(q[0],p[0]),matvec(Rp,sub(q[1],p[1]))))
        err = [sub(t,s) for t,s in zip(f,e)]
        assert sub(Rp,R) == scale(den,add(err[1],err[4]))
        assert sub(dy,u) == scale(den,add(add(err[0],err[2]),
                            add(matvec(R,err[3]),matvec(sub(Rp,R),sub(q[1],p[1])))))
        assert sq(sub(dy,u)) <= 12*N**2*errors
    print("100 packet pairs: both error identities and the charge", H)


def check_planes():
    for _ in range(120):
        w,a,R,u = vec(3,80), vec(3*M,123), vec(3*M,650), vec(3,800)
        P = []
        for label in range(11):
            z = vec(M)
            x = sub(add(w,scale(label,u)),matvec(R,z))
            A = add(a,scale(label,R))
            assert max(map(abs, x+z+A)) < 1
            P.append((x,z,A))
        restored = sub(P[1][2],P[0][2])
        assert restored == R
        vals = [add(x,matvec(restored,z)) for x,z,A in P]
        assert sub(vals[1],vals[0]) == u
        for label,val in enumerate(vals):
            assert sub(val,vals[0]) == scale(label,u)
            assert sub(P[label][2],a) == scale(label,R)
    print("120 independent plane samples on 11 labels")


def choi(u,z):
    return sum((u[i]**2+u[i-1]**2)*z[i]**2 for i in range(3))-2*sum(
               u[i]*z[i]*u[j]*z[j] for j in range(3) for i in range(j))


def check_quartic():
    basis = [(1,0,0),(0,1,0),(0,0,1)]
    for i,z in enumerate(basis):
        assert choi(basis[i-1],z) == 1
        assert choi(basis[(i+1)%3],z) == 0
    chars = []
    for v in product((-1,1),repeat=3):
        assert choi(v,v) == 0
        chars.append([1]+[v[i-1]*v[i] for i in range(3)])
    for i,j in product(range(4),repeat=2):
        assert sum(v[i]*v[j] for v in chars) == 8*(i == j)
    print("Choi coordinate tests and exact sign-character Gram matrix")


if __name__ == '__main__':
    check_quartic()
    check_shares()
    check_planes()
