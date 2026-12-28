"""Exact finite checks for the entropy and dimension reductions in D--F.

The small forms below are not assumed to meet the asymptotic existence
conditions. We use the actual nullities and test the unrelaxed inequalities.
"""
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

from verify_sharp import acting, dot, kernel, rank, restrict
from verify_stabilizers import binary_mask, dim, trace_space, xorrows

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def basis(rows):
    pivots = {}
    for v in rows:
        while v:
            i = v.bit_length()-1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return tuple(pivots.values())


def blocks(m):
    return range(1 << m)


def direct_sum(forms):
    out = []
    for rows in forms:
        start = len(out)
        out.extend(v << start for v in rows)
    return tuple(out)


def symplectic(s, M, rng):
    D = s*M
    while True:
        J = [1 << (i ^ 1) for i in range(D)]
        for i, j in combinations(range(D), 2):
            if i//s != j//s and rng.getrandbits(1):
                J[i] |= 1 << j
                J[j] |= 1 << i
        if rank(J) == D:
            return tuple(J)


def isotropic(J, d, rng):
    out = []
    D = len(J)
    while len(out) < d:
        ann = kernel([acting(J, v) for v in out], D)
        v = xorrows(ann, rng.randrange(1 << len(ann)))
        if rank(out+[v]) > len(out):
            out.append(v)
    return tuple(out)


def sample(J, d, rng, changes):
    # L = diag(A0^perp) + (A0,0), followed by independent local
    # symplectic transvections. This controls the exact Schmidt rank.
    D = len(J)
    A0 = isotropic(J, d, rng)
    ann = kernel([acting(J, v) for v in A0], D)
    L = A0 + tuple(x | (x << D) for x in ann)
    for _ in range(changes):
        offset = rng.choice([0, D])
        v = rng.randrange(1 << D)
        phi = acting(J, v)
        L = tuple(x ^ ((v << offset) if dot(x >> offset, phi) else 0) for x in L)
    assert len(L) == rank(L) == D and not any(restrict(direct_sum([J, J]), L))
    return L


def masks(n, M):
    return [binary_mask(S, M) for S in blocks(n)]


def cut_check(s, M, n, d, changes, rng):
    N = M*n
    D = N*s
    J = direct_sum(symplectic(s, M, rng) for _ in range(n))
    L = sample(J, d, rng, changes)
    allbits = (1 << D)-1
    A = trace_space(L, allbits)
    B = tuple(x >> D for x in trace_space(L, allbits << D))
    assert len(A) == len(B) == d
    js = [acting(J, x) for x in A]
    ks = [acting(J, x) for x in B]
    keep = [binary_mask(T, s) for T in blocks(N)]
    site = masks(n, M)
    flip = (1 << n)-1
    cuts = [d-dim(A, keep[site[S]])-dim(A, keep[site[flip ^ S]]) for S in blocks(n)]
    u2 = x0 = z0 = 0
    for j in range(n):
        ker = trace_space(A, (1 << ((j+1)*s*M))-1)
        projected = basis(v & keep[site[1 << j]] for v in ker)
        u2 += rank(restrict(J, projected))
        rows = [acting(J, v) for v in projected]
        for a in range(M):
            g = keep[1 << (M*j+a)]
            x0 += dim(projected, g)
            z0 += rank([r & g for r in rows])
    assert u2 * (1 << n) <= 2*sum(cuts)
    for S in blocks(n):
        crossing = [v & keep[site[S]] for v in A]
        assert rank(restrict(J, crossing)) <= cuts[S]

    @lru_cache(None)
    def stuff(T):
        mask = keep[T]
        null = mask.bit_count()-rank([J[j] & mask for j in range(D) if mask >> j & 1])
        y = dim(B, mask)
        z = rank([v & mask for v in ks])
        assert y-z <= null and 2*y <= mask.bit_count()+null
        return y, z, null

    @lru_cache(None)
    def column(G):
        g = keep[G]
        x = dim(A, g)
        lam = rank([v & g for v in js])
        W = basis(v >> D for v in trace_space(L, g | (allbits << D)))
        assert len(W) == d+n*s-lam-x
        return x, lam, W

    @lru_cache(None)
    def value(G, T):
        x, lam, W = column(G)
        w = dim(W, keep[T])
        y, z, _ = stuff(T)
        assert x+w == dim(L, keep[G] | (keep[T] << D))
        assert w-y <= len(W)-d and w+z <= keep[T].bit_count()
        return keep[T].bit_count()-w

    def test(cols, sets, X, Lam):
        U = 0
        size = repeated = P = C = overlap_cost = 0
        for G, T in zip(cols, sets):
            C += value(G, T)
            shared = U & T
            size += keep[T].bit_count()
            repeated += keep[shared].bit_count()
            overlap_cost += stuff(shared)[2]
            P += stuff(T)[0]
            U |= T
        y, z, _ = stuff(U)
        P -= y
        missing = D-keep[U].bit_count()
        assert repeated == size+missing-D
        assert C >= z+P-overlap_cost
        assert C >= X+Lam+repeated-missing-y-P
        assert C >= repeated+z-d+X-P
        assert 2*C >= 2*(X-d)+repeated-overlap_cost

    total = SX = nt = 0
    orders = tuple(permutations(range(M)))
    for choices in product(orders, repeat=n):
        cols = tuple(sum(1 << (M*j+choices[j][i]) for j in range(n)) for i in range(M))
        X = sum(column(G)[0] for G in cols)
        Lam = sum(column(G)[1] for G in cols)
        assert X <= d <= Lam and X <= x0 and Lam >= z0
        SX += X
        total += 1
        if N <= 4:
            tuples = product(blocks(N), repeat=M)
        else:
            tuples = [cols, [0]*M, [(1 << N)-1]*M,
                      [rng.randrange(1 << N) for _ in cols]]
        for sets in tuples:
            test(cols, sets, X, Lam)
            nt += 1
    assert total*sum(cuts) <= (1 << n)*(d*total-SX)
    return total, nt


def repeated_coordinates():
    rng = Random(213)
    totals = [0, 0, 0]
    for s, M, n in [(2, 2, 2), (4, 2, 2), (2, 2, 3), (2, 3, 2), (4, 3, 2), (2, 3, 3)]:
        D = n*M*s
        for d in range(0, D//2+1):
            for changes in [0, 1, 3*D]:
                a, b = cut_check(s, M, n, d, changes, rng)
                totals = [totals[0]+1, totals[1]+a, totals[2]+b]
    print("Pure stabilizers, first partitions, simultaneous cuts:", *totals)

def rank_cut(W, s, k, M):
    cap = s-k-2
    T = max(blocks(M), key=lambda S: dim(W, binary_mask(S, s))-cap*S.bit_count())
    residual = basis(x & ~binary_mask(T, s) for x in W)
    for S in blocks(M):
        assert dim(residual, binary_mask(S, s)) <= cap*(S & ~T).bit_count()
    return T, residual


def restrict_projection(B, mask, graph, D):
    # Intersect with the graph in one block before projecting off it.
    allowed = [1 << j for j in range(D) if not mask >> j & 1]+list(graph)
    annihilator = kernel(allowed, D)
    eqs = [sum(dot(x, v) << j for j, x in enumerate(B)) for v in annihilator]
    projected = [xorrows(B, a) & ~mask for a in kernel(eqs, len(B))]
    assert rank(projected) == len(projected)
    return tuple(projected)


def avoid_pair(Ws, s, k, M, rng, common_graphs):
    D = s*M
    cap = s-k-2
    flags = list(common_graphs)
    orig = [rank_cut(W, s, k, M) for W in Ws]
    active = list(orig)
    tested = skipped = 0
    for j in range(M):
        involved = [i for i, (T, _) in enumerate(active) if not T >> j & 1]
        if not involved:
            skipped += 1
            continue
        graph = []
        mask = binary_mask(1 << j, s)
        rest = ((1 << M)-1) ^ ((1 << (j+1))-1)
        for ell in range(k):
            choices = [((1 << ell) | (u << k)) << (s*j) for u in blocks(s-k)]
            eligible = set(choices)
            for i in involved:
                T, B = active[i]
                pr = restrict_projection(B, mask, graph, D)
                tight = []
                for S in blocks(M):
                    if S & ~(rest & ~T):
                        continue
                    w = dim(pr, binary_mask(S, s))
                    assert w <= cap*S.bit_count()
                    if w == cap*S.bit_count():
                        tight.append(S)
                union = 0
                for S in tight:
                    union |= S
                assert union in tight
                within = trace_space(B, binary_mask(union, s) | mask)
                forbidden = basis([v & mask for v in within]+graph)
                assert len(forbidden) == len(within)-cap*union.bit_count()+ell <= cap+ell
                bad = [v for v in choices if rank(forbidden+(v,)) == len(forbidden)]
                assert 4*len(bad) <= len(choices)
                eligible.difference_update(bad)
                tested += 1
            assert 2*len(eligible) >= len(choices)
            graph.append(rng.choice(sorted(eligible)))
        flags[j] = tuple(graph)
        for i in involved:
            T, B = active[i]
            B = restrict_projection(B, mask, graph, D)
            active[i] = (T, B)
            for S in blocks(M):
                assert dim(B, binary_mask(S, s)) <= cap*(S & rest & ~T).bit_count()
    allgraphs = sum(flags, ())
    for (T, B), (_, new) in zip(orig, active):
        assert not new
        assert rank(allgraphs+B) == len(allgraphs)+len(B)
        if T == (1 << M)-1:
            assert not B
    # Pauli supports common to both messages have exactly the same
    # intersection as after pruning at the original fixed flags.
    inter = (orig[0][0] & orig[1][0])
    common = sum((common_graphs[j] for j in range(M) if inter >> j & 1), ())
    checks = [y for W in Ws for y in kernel(W, D)]
    assert rank(checks+kernel(allgraphs, D)) == rank(checks+kernel(common, D))
    return tested, skipped


def avoidance():
    rng = Random(347)
    totals = [0, 0, 0]
    for s, k in [(4, 1), (6, 2), (6, 3), (8, 2), (8, 5)]:
        for M in [1, 2, 4, 5]:
            D = s*M
            for _ in range(50):
                Ws = []
                for _i in range(2):
                    d = rng.randrange(D+1)
                    W = [rng.getrandbits(D) for _ in range(d)]
                    if rng.getrandbits(1):
                        W.extend([1 << r for r in range(D) if rng.randrange(4) == 0])
                    Ws.append(basis(W))
                graphs = [tuple(((1 << i) | (rng.getrandbits(s-k) << k)) << (s*j)
                                for i in range(k)) for j in range(M)]
                a, b = avoid_pair(Ws, s, k, M, rng, graphs)
                totals = [totals[0]+1, totals[1]+a, totals[2]+b]
    print("Input pairs, constrained columns, unchanged blocks:", *totals)

def odd_observations():
    # The two fermionic modes on two qubits. First mode X I, Z I.
    # Second mode Z X, I Z. Parity conjugates both odd parts to minus.
    from fractions import Fraction as F
    from verify_prediction import inv
    from verify_collision import mul, tr, transpose, diag

    rng = Random(501)
    parity = [1, -1, -1, 1]
    odd = [(i, j) for i in range(4) for j in range(4) if parity[i] != parity[j]]
    strict = 0
    for _ in range(32):
        g = [[rng.randrange(-4, 5) for _ in range(4)] for _ in range(4)]
        gram = mul(g, transpose(g))
        R = [[gram[i][j]+int(i == j) for j in range(4)] for i in range(4)]
        # The inequalities are homogeneous, so omit division by trace.
        sigma = [[R[i][j] if parity[i] == parity[j] else 0
                  for j in range(4)] for i in range(4)]
        delta = [[R[i][j]-sigma[i][j] for j in range(4)] for i in range(4)]
        v = [delta[i][j] for i, j in odd]
        p = [(sigma[0][0]+sigma[t][t], tr(sigma)-sigma[0][0]-sigma[t][t])
             for t in (1, 2)]
        d = [delta[0][2]+delta[1][3], delta[0][1]-delta[2][3]]
        for u in (F(1, 1024), F(1, 5), F(1, 2), F(9, 10), F(1)):
            alpha = 2-u
            cost = [[(j == l)*sigma[i][k]+u*(i == k)*sigma[l][j]
                     for k, l in odd] for i, j in odd]
            f = mul([v], inv(cost), transpose([v]))[0][0]
            lower = 0
            obs = []
            for mode, ((x, y), z) in enumerate(zip(p, d)):
                A = diag([0]*4)
                step = 2-mode
                for c in (0, 3-step):
                    sign = -1 if mode and c else 1
                    A[c][c+step] = sign*z/(alpha*x+u*y)
                    A[c+step][c] = sign*z/(alpha*y+u*x)
                lower += z*z*(1/(alpha*x+u*y)+1/(alpha*y+u*x))
                obs.append(A)
                w = u/alpha
                assert w*(x+y)**2 <= (x+w*y)*(y+w*x)
            A, B = obs
            assert mul(A, transpose(B)) == [[-z for z in row] for row in mul(transpose(B), A)]
            C = [[x+y for x, y in zip(row, line)] for row, line in zip(A, B)]
            value = (2*tr(mul(delta, C))-tr(mul(sigma, C, transpose(C)))
                     -u*tr(mul(sigma, transpose(C), C)))
            assert f >= value >= lower
            strict += int(f > value > lower)
    assert strict
    print("Odd matrix resolvents: 160 exact inequalities, strict at both steps:", strict)


if __name__ == "__main__":
    repeated_coordinates()
    avoidance()
    odd_observations()
