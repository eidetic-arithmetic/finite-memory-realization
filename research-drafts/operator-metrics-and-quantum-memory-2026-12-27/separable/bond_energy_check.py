"""Exact finite checks for bond-energy.tex. Run with Python 3 and SymPy."""
from itertools import product
from sympy import (I, Matrix, Rational as R, diag, eye, kronecker_product as tensor,
                   simplify, sqrt, symbols, zeros)


def permutations_and_rotations():
    # Four orthonormal right Schmidt vectors with amplitudes 4/5,3/5.
    u = Matrix([[4, 0, 0, -3], [0, 3, -4, 0],
                [0, 4, 3, 0], [3, 0, 0, 4]])/5
    assert u.T*u == eye(4)
    # Each interior step permutes the incoming value and emits a record
    # in one of two bases. The virtual probabilities remain diagonal.
    stages = []
    weights = Matrix([8, 6, 4, 3])/sqrt(125)
    first = zeros(16, 1)
    for j in range(4):
        first[5*j, 0] = weights[j]
    assert first.dot(first) == 1
    stages.append(first)
    permutations = [[3, 2, 0, 1], [2, 1, 0, 3], [1, 3, 0, 2]]
    weights_list = [weights]
    for i, perm in enumerate(permutations):
        w = zeros(16, 4)
        new = zeros(4, 1)
        for j, k in enumerate(perm):
            for s in range(4):
                w[4*s+k, j] = u[s, (j+i) % 4]
            new[k] = weights[j]
        assert w.T*w == eye(4)
        stages.append(w)
        weights = new
        weights_list.append(weights)
    stages.append(u)
    return stages, weights_list


def check_ensemble():
    stages, weights = permutations_and_rotations()
    # Average all earlier outcome histories on the virtual space, then
    # insert the current instrument and propagate across one more site.
    for D in (1, 2, 3, 4):
        groups = []
        for v in weights:
            order = sorted(range(4), key=lambda i: -v[i]**2)
            parts = [order[:D]]+[[i] for i in order[D:]]
            groups.append([diag(*[int(i in p) for i in range(4)]) for p in parts])
        # Prefix mixtures of virtual states after the complete instrument.
        state = eye(1)
        for j, (stage, projections) in enumerate(zip(stages, groups)):
            y = stage*state*stage.T
            virt = sum((y[s:s+4, s:s+4] for s in range(0, 16, 4)), zeros(4))
            assert virt == diag(*(v*v for v in weights[j]))
            state = sum((p*virt*p for p in projections), zeros(4))
            assert state == virt
            assert all(p.rank() <= D for p in projections)
            second = stages[j+1]
            before = tensor(eye(4), second)*y*tensor(eye(4), second.T)
            after = zeros(before.rows)
            for p in projections:
                a = tensor(eye(4), second*p)
                after += a*y*a.T
            # Both adjacent-site marginals agree before and after rounding.
            m = second.rows
            for i, k in product(range(4), repeat=2):
                assert (before-after)[m*i:m*(i+1), m*k:m*(k+1)].trace() == 0
            assert sum(((before-after)[s:s+m, s:s+m]
                        for s in range(0, before.rows, m)), zeros(m)) == zeros(m)
    print("16 measured Schmidt cuts, ranks and both marginal identities")


def check_ground_equation():
    # Choose an exact two-site Hamiltonian with prescribed ground state
    # via its spectral projectors, including a nontrivial decoupled part.
    v = Matrix([8, 6, 4, 3])/sqrt(125)
    phi = Matrix([v[i] if i == j else 0 for i, j in product(range(4), repeat=2)])
    q = eye(16)-phi*phi.T
    g = diag(0, 1, 3, 7)
    h0 = tensor(g, eye(4))+tensor(eye(4), 2*g)
    H = q*(h0+eye(16))*q-2*eye(16)
    h = H-h0
    assert H*phi == -2*phi
    for d in range(1, 5):
        bad = tensor(diag(*[int(i >= d) for i in range(4)]), eye(4))*phi
        good = phi-bad
        assert -2*bad.dot(h*good) == 2*bad.dot((H+2*eye(16))*bad)
    print("4 exact single-cut energy identities")


def check_crossing():
    # Real orthogonal complex structure for a crossing singular value s.
    Z = diag(1, -1)
    X, Y = Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]])
    gamma = [tensor(Z, eye(2)), tensor(Y, eye(2)), tensor(X, Z), tensor(X, Y)]
    for t in (R(1, 7), R(1, 3), R(2, 3), R(1)):
        c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        J = Matrix([[0, c, -s, 0], [-c, 0, 0, -s],
                    [s, 0, 0, -c], [0, s, c, 0]])
        assert J.T == -J and J*J == -eye(4)
        a = []
        for j in range(4):
            g = sum((J[k, j]*gamma[k] for k in range(4)), zeros(4))
            a.append((gamma[j]+I*g)/2)
        N = sum((x.H*x for x in a), zeros(4))/2
        P = ((eye(4)-N)*(eye(4)-N/2)).expand()
        assert P.trace() == 1 and (P*P-P).expand() == zeros(4)
        assert all((x*P).expand() == zeros(4) for x in a)
        left = Matrix(2, 2, lambda i, j: P[2*i:2*i+2, 2*j:2*j+2].trace())
        assert left.det() == s**2/4
        for i, j in product(range(4), repeat=2):
            if i != j:
                assert (P*I*gamma[i]*gamma[j]).trace().expand() == J[i, j]
    print("4 exact crossing covariances, projectors and Schmidt products")


def check_exponents():
    q, s = symbols("q s")
    tail = -(q-1)*s+(q*q-1)/24
    assert simplify(tail.subs(q, 12*s)+6*(s-R(1, 12))**2) == 0
    threshold = R(1, 12)+1/sqrt(3)
    assert simplify(tail.subs({q: 12*threshold, s: threshold})+2) == 0
    assert simplify(2/threshold-24/(1+sqrt(48))) == 0
    assert 3 < 2/threshold < R(31, 10) < 4 < 24/(1+sqrt(24))
    print("critical exponent and strict comparison checked")


if __name__ == "__main__":
    check_ensemble()
    check_ground_equation()
    check_crossing()
    check_exponents()
