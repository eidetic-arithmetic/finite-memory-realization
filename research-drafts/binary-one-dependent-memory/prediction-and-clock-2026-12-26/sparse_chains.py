"""Exact finite Choi, Fourier-fiber, and calibrated source checks."""

from itertools import product

import sympy as s


def dft4(values, frequency):
    return sum((s.I**(-j*frequency)*value for j,value in enumerate(values)),
               values[0]*0) / 4


def psd2(M):
    assert M == M.adjoint()
    assert M[0,0] >= 0 and M[1,1] >= 0 and s.simplify(M.det()) >= 0


def choi_check():
    eye = s.eye(2)
    v = s.Matrix([3,4])/5
    a = s.diag(1,0)
    b = v*v.T
    # Trace-two Choi points average to I, which maximizes determinant.
    points = [2*a, 2*b, 2*(eye-a), 2*(eye-b)]
    roots = [point/s.sqrt(2) for point in points]
    assert all(root*root == point for root,point in zip(roots,points))
    assert sum(points,s.zeros(2))/4 == eye
    Bs, ss = [], []
    for frequency in range(4):
        K = dft4(roots,frequency).applyfunc(s.expand)
        B = (K*K.adjoint()).applyfunc(s.expand)
        weight = s.trace(B)
        psd2(weight*eye-B)
        Bs.append(B)
        ss.append(weight)
    assert sum(Bs,s.zeros(2)) == eye
    assert sum(ss) == 2
    psd2(Bs[0] - eye/2 + eye/8)
    print("Exact Parseval, Choi domination, and constant-mode inequalities checked.")


def fiber_average():
    k = 3
    four_roots = [s.I**i for i in range(4)]
    phase_gauges = ((1,1,-1,1),(1,s.I,1,1),(1,-1,s.I,1))
    transformed = [[s.expand(dft4(values,n)) for n in range(4)] for values in phase_gauges]
    Fourier = {}
    for n in product(range(4),repeat=k):
        C = sum(s.prod(transformed[j][(x-b)%4] for j,x in enumerate(n)) for b in (0,1))/2
        Fourier[n] = s.expand(C)
    assert s.expand(sum(C*s.conjugate(C) for C in Fourier.values())) == s.Rational(1,2)
    common = {0,1,2}
    good = {n:C for n,C in Fourier.items() if 0 in n and set(n) <= common}
    classes = {}
    for n in good:
        relative = tuple((x-n[0])%4 for x in n)
        classes.setdefault(relative,[]).append(n)
    direct = [0]*4
    for x in product(range(4),repeat=k):
        F = s.expand(sum(C*four_roots[sum(a*b for a,b in zip(n,x))%4] for n,C in Fourier.items()))
        target = (1+four_roots[sum(x)%4])/2
        target *= s.prod(gauge[j] for gauge,j in zip(phase_gauges,x))
        assert s.expand(F-target) == 0
        G = s.expand(sum(C*four_roots[sum(a*b for a,b in zip(n,x))%4] for n,C in good.items()))
        direct[sum(x)%4] += s.expand(G*s.conjugate(G))/4**(k-1)
    for theta in range(4):
        by_class = 0
        for modes in classes.values():
            representative = modes[0]
            G = 0
            for n in modes:
                delta = tuple((x-y)%4 for x,y in zip(n,representative))
                assert len(set(delta)) == 1 and delta[0] in common
                G += good[n]*four_roots[delta[0]*theta%4]
            by_class += s.expand(G*s.conjugate(G))
        assert by_class == direct[theta]
    print(f"Direct Fourier fiber averages agree with the {len(classes)} diagonal-translation classes.")


def mass(word, actions, initial):
    for symbol in word:
        initial = actions[symbol]*initial
    return sum(initial)


def source_panels():
    Q = s.Rational
    sine = [0,1,0,-1]
    z = [Q(x*x,32)*(Q(3,2)+x)**2 for x in sine]
    lam, mu = Q(2,5), Q(3,5)
    zero = s.zeros(7)
    one = s.zeros(7)
    zero[1,0] = one[0,0] = Q(1,2)
    for j in range(4):
        zero[1+(j+1)%4,1+j] = Q(1,2)
        one[5,1+j] = (1-z[j])/2
        one[6,1+j] = z[j]/2
    zero[5,5], zero[6,6] = lam, mu
    one[0,5], one[0,6] = 1-lam, 1-mu
    actions = {"0":zero,"1":one}
    (initial,) = (zero+one-s.eye(7)).nullspace()
    initial /= sum(initial)
    assert min(initial)>0
    prefix = mass("110",actions,initial)
    conditional = zero*one*one*initial/prefix
    assert conditional == s.eye(7)[:,1]

    # The same calibration for the one-dependent source on a finite phase orbit.
    reset = s.ones(6,1)/6
    G = s.zeros(6)
    Prep = s.eye(6)[:,0]*s.ones(1,6)
    C = s.zeros(6)
    for j in range(4):
        G[(j+1)%4,j] = 1
        C[4,j],C[5,j] = 1-z[j],z[j]
    G[4,4]=G[5,5]=C[4,4]=C[5,5]=1
    D = G.copy()
    r = Q(5,4)
    D[5,5] = r
    normalized = {symbol:M/64 for symbol,M in zip("GJCD",(G,Prep,C,D))}
    total = sum(normalized.values(),s.zeros(6))
    residual = reset*s.ones(1,6) - total
    assert min(residual)>=0 and residual+total==reset*s.ones(1,6)
    checked = 0
    for exponents in product(range(3),repeat=3):
        total_zeros = sum(exponents)
        j = total_zeros%4
        for n in (0,1,2,3):
            w = "110"+"0"*total_zeros+"1"+"0"*n
            scale = prefix*Q(1,2)**(total_zeros+1)*mu**n
            assert mass(w,actions,initial)/scale == z[j] + (lam/mu)**n*(1-z[j])
            w = "J"+"G"*total_zeros+"C"+"D"*n
            scale = Q(1,64)**len(w)*r**n
            assert mass(w,normalized,reset)/scale == z[j] + r**(-n)*(1-z[j])
            checked += 2
    print(f"{checked} exact calibrated panel readings across the binary and one-dependent examples.")


if __name__ == "__main__":
    choi_check()
    fiber_average()
    source_panels()
