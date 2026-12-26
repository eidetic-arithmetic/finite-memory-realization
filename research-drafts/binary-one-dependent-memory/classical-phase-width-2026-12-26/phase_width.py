"""Exact checks of the circle, Fourier, and slicing identities in the ridge proof."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from random import Random

import sympy as s


def overlap_counts(A, B, modulus):
    return Counter((a+b) % modulus for a,b in product(A,B))


def check_pollard():
    checks = 0
    for modulus in (2,3,5,7):
        subsets = [tuple(j for j in range(modulus) if mask & (1<<j))
                   for mask in range(1,1<<modulus)]
        for A,B in product(subsets,repeat=2):
            overlap = overlap_counts(A,B,modulus)
            for threshold in range(1,min(len(A),len(B))+1):
                assert sum(min(value,threshold) for value in overlap.values()) >= (
                    threshold*min(modulus,len(A)+len(B)-threshold))
                checks += 1
    assert len(overlap_counts((0,2),(0,2),4)) == 2 < 3
    print(f"{checks} exact prime-circle truncation inequalities; composite obstruction reproduced.")


def arc_overlap(x, a, b):
    return sum(max(0,min(a/2,x+j+b/2)-max(-a/2,x+j-b/2)) for j in (-1,0,1))


def integral_linear(points, f, cutoff=None):
    area = 0
    for left,right in zip(points,points[1:]):
        low,high = f(left),f(right)
        width = right-left
        if cutoff is None:
            area += width*(low+high)/2
        elif max(low,high) <= cutoff:
            area += width*(low+high)/2
        elif min(low,high) >= cutoff:
            area += width*cutoff
        else:
            small,big = sorted((low,high))
            triangle_width = width*(cutoff-small)/(big-small)
            area += width*cutoff-triangle_width*(cutoff-small)/2
    return area


def check_arcs():
    checks = 0
    for a,b in product([Q(i,12) for i in range(1,13)],repeat=2):
        breaks = {Q(0),Q(1,2)}
        for j,sign1,sign2 in product((-1,0,1),(-1,1),(-1,1)):
            x = sign1*a/2+sign2*b/2-j
            if 0 <= x <= Q(1,2):
                breaks.add(x)
        points = sorted(breaks)
        f = lambda x: arc_overlap(x,a,b)
        assert [f(x) for x in points] == sorted((f(x) for x in points),reverse=True)
        for i in range(1,25):
            threshold = Q(i,24)
            if threshold <= min(a,b):
                exact = 2*integral_linear(points,f,threshold)
                assert exact == threshold*min(1,a+b-threshold)
                checks += 1
        for j in range(1,13):
            length = Q(j,12)
            boundary = f(length/2)
            restricted = [x for x in points if x < length/2]+[length/2]
            lhs = 2*integral_linear(restricted,f)
            rhs = length*boundary+a*b-2*integral_linear(points,f,boundary)
            assert lhs == rhs
            checks += 1
    print(f"{checks} exact centered-arc overlap and concentration equalities.")


def fourier_counter(weights, mode):
    total = sum(weights.values())
    counts = Counter()
    for value,weight in weights.items():
        counts[sum(a*b for a,b in zip(value,mode)) % 4] += weight
    return Q(counts[0]-counts[2],total)+s.I*Q(counts[3]-counts[1],total)


def squared(value):
    return s.expand(value*s.conjugate(value))


def check_spreads_and_conditioning():
    rng = Random(20261226)
    grid = list(product(range(4),repeat=3))
    laws = [{x:rng.randrange(1,9) for x in grid} for _ in range(3)]
    norm_squares = [{u:Q(*map(int,squared(fourier_counter(weights,u)).as_numer_denom()))
                     for u in grid} for weights in laws]
    for weights, squares in zip(laws,norm_squares):
        assert sum(squares.values()) == Q(len(grid)*sum(n*n for n in weights.values()),
                                         sum(weights.values())**2)
        # On a finite grid this is the squared triangle inequality, tested
        # without taking approximate square roots.
        for u,v in product(grid,repeat=2):
            target = tuple((a+b)%4 for a,b in zip(u,v))
            a,b,c = 1-squares[u],1-squares[v],1-squares[target]
            assert c <= a+b or (c-a-b)**2 <= 4*a*b
    denominators = [sum(law.values()) for law in laws]
    conditioned = [{t:{point[1:]:weight for point,weight in law.items() if point[0]==t}
                    for t in range(4)} for law in laws]
    conditional_transforms = [
        {(t,u):fourier_counter(slot[t],u) for t in range(4) for u in product(range(4),repeat=2)}
        for slot in conditioned
    ]
    for mode in grid:
        direct = s.prod(fourier_counter(weights,mode) for weights in laws)
        by_conditioning = 0
        for cuts in product(range(4),repeat=3):
            probability = s.prod(Q(sum(slot[t].values()),denom)
                                 for slot,t,denom in zip(conditioned,cuts,denominators))
            response = s.prod(slot[t,mode[1:]] for slot,t in zip(conditional_transforms,cuts))
            by_conditioning += probability*s.I**(-mode[0]*sum(cuts))*response
        assert s.expand(direct-by_conditioning) == 0
    print("Exact spread triangles, Parseval, and conditional-convolution identity checked on 64 modes.")


def fejer_coefficients(order):
    return {i:Q(order-abs(i),order) for i in range(1-order,order)}


def check_short_relations():
    def integral(frequencies, order, half_shifts):
        coefficients = fejer_coefficients(order)
        constant = Q(0)
        for powers in product(coefficients,repeat=len(frequencies)):
            vector = [sum(i*u[j] for i,u in zip(powers,frequencies))
                      for j in range(len(frequencies[0]))]
            if not any(vector):
                odd = sum(i for i,shifted in zip(powers,half_shifts) if shifted) % 2
                sign = -1 if odd else 1
                constant += sign*s.prod(coefficients[i] for i in powers)
        return constant
    for n in (2,3,4):
        # Real rank one but no short relations among these high frequencies.
        powers = [(10**j,0) for j in range(5)]
        assert integral(powers,n,(True,False,True,False,True)) == 1
        assert integral([(1,0),(0,1),(1,1)],n,(False,False,False)) > 1

    def wrap(x):
        return x - (x+Q(1,2))//1
    frequencies = [(1,0),(0,1),(1,1),(2,-1)]
    relations = [(-1,-1,1,0),(-2,1,0,1)]
    centers = [Q(1,3),Q(1,5),Q(8,15),Q(7,15)]
    rho = Q(1,24)
    count = 0
    for a,b in product(range(-4,5),repeat=2):
        x = (Q(1,3)+Q(a,200),Q(1,5)+Q(b,200))
        lifted = [wrap(sum(u*v for u,v in zip(freq,x))-center)
                  for freq,center in zip(frequencies,centers)]
        if max(map(abs,lifted)) <= rho:
            assert all(sum(u*v for u,v in zip(relation,lifted)) == 0 for relation in relations)
            count += 1
    assert count > 0
    print(f"Fejér constant terms and short-relation lift constraints verified ({count} rational points).")


def check_quotient_and_folding():
    rng = Random(52)
    for dimension in (2,3,5):
        for _ in range(16):
            frequencies = {tuple(rng.randrange(-3,4) for _ in range(dimension)) for _ in range(14)}
            frequencies.discard((0,)*dimension)
            projected = [{u[:j]+u[j+1:] for u in frequencies} for j in (0,1)]
            assert len(projected[0])*len(projected[1]) >= len(frequencies)
            choice = max(projected,key=len)
            choice.discard((0,)*(dimension-1))
            available = choice | {(0,)*(dimension-1)}
            multi = {(0,)*(dimension-1)}
            for count in range(1,4):
                multi = {tuple(a+b for a,b in zip(u,v)) for u,v in product(multi,available)}
                assert len(multi) >= count*len(choice)+1
    # Grouping a v-density over the preimages of mv, with integral square roots
    # for the group sums, gives an exact finite Haar analogue of H_v <= H_mv.
    for groups in (((3,4),(5,12),(8,15)),((1,2,2),(2,3,6),(1,4,8),(6,6,7))):
        squares = [sum(x*x for x in group) for group in groups]
        roots = [s.sqrt(x) for x in squares]
        assert all(x.is_Integer for x in roots)
        fine = Q(sum(map(sum,groups))**2, len(groups)*len(groups[0])*sum(squares))
        folded = Q(int(sum(roots))**2, len(groups)*sum(squares))
        assert fine <= folded
    print("48 quotient sumset tests and exact primitive-phase folding inequalities passed.")


def evaluate(poly, torsion):
    return s.expand(sum(value*s.I**sum(a*b for a,b in zip(mode,torsion))
                        for mode,value in poly.items()))


def check_dual_and_boundary():
    modes = [(1,0),(0,1),(1,1)]
    f = {(0,0):s.Integer(3)}
    for mode in modes:
        f[mode] = f[tuple(-i for i in mode)] = s.Rational(1,2)
    for order in (2,5,11):
        # Shift every primitive-line Fejér kernel by a half turn and subtract constants.
        test = {(0,0):s.Integer(1)}
        for mode in modes:
            for j,value in fejer_coefficients(order).items():
                if j:
                    test[tuple(j*i for i in mode)] = value*(-1 if j%2 else 1)
        pairing = sum(c*test.get(tuple(-i for i in u),0) for u,c in f.items())
        assert pairing == Q(3,order)
    for x,y in product(range(4),repeat=2):
        identity = squared(1+s.I**x+s.I**(-y))
        assert 2*evaluate(f,(x,y))-3 == identity
    # Slicing at the first coordinate commutes with projection on an
    # arbitrary lower-dimensional primitive direction in the other factors.
    rng = Random(51)
    primitive = s.Matrix([1,2,-1,3])
    for _ in range(12):
        full = {tuple(rng.randrange(-3,4) for _ in range(5)):rng.randrange(-5,6)
                for _ in range(24)}
        for m in range(-2,3):
            full[(m,*(m*primitive))] = rng.randrange(-5,6)
        for t in range(4):
            sliced = defaultdict(int)
            for u,coefficient in full.items():
                sliced[u[1:]] += coefficient*s.I**(t*u[0])
            in_line = lambda v: all(v[j]==primitive[j]*v[0] for j in range(4))
            lower = s.expand(sum(c for u,c in sliced.items() if in_line(u)))
            upper = s.expand(sum(c*s.I**(t*u[0]) for u,c in full.items() if in_line(u[1:])))
            assert lower == upper
    print("Exact primitive-line boundary test and rank-reducing slice identities passed.")


def finite_margin_checks():
    # Exact sine-window autocorrelation bounds, in the cyclotomic field.
    checks = 0
    for n in (2, 4, 6, 10):
        theta = s.pi / (n + 2)
        weights = [s.sqrt(s.Rational(2, n + 2))*s.sin(theta*(j + 1))
                   for j in range(n + 1)]
        for lag in range(n + 3):
            value = s.simplify(sum(a*b for a,b in zip(weights, weights[lag:])))
            loss = s.simplify(lag**2 * (1 - s.cos(theta)) - (1 - value))
            assert value.is_nonnegative and loss.is_nonnegative
            if lag < 2:
                assert loss == 0
            checks += 1
    print(f"{checks} normalized sine-kernel coefficients and loss bounds checked.")


if __name__ == "__main__":
    check_pollard()
    check_arcs()
    check_spreads_and_conditioning()
    check_short_relations()
    check_quotient_and_folding()
    check_dual_and_boundary()
    finite_margin_checks()
