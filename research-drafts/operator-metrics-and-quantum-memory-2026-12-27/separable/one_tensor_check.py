"""Exact checks on the projected transfer and the one-Majorana link."""
from itertools import combinations, product
from sympy import Matrix, Rational as Q, diag, eye, simplify, sqrt, zeros


def shift_register():
    # Emit the oldest of two bits, append a new bit and emit its coherent copy.
    # Project to 00 and the symmetric single-excitation vector.
    t = 3-Q(1, 300)
    p = (t**2-1)/8
    w = (p, 1-p)
    rho = diag(*(a*b for a in w for b in w))
    U = Matrix([[1, 0], [0, 1/sqrt(2)], [0, 1/sqrt(2)], [0, 0]])
    P = U*U.T
    assert P*rho == rho*P
    tau = 1-(rho*P).trace()
    assert tau == 1-p
    A = []
    for x, y in product(range(2), repeat=2):
        K = zeros(4)
        for j in range(2):
            K[2*j+y, 2*x+j] = sqrt(w[y])
        A.append(K)
    B = [U.T*K*U for K in A]

    def transfer(tensor, X):
        return sum((a.T*X*a for a in tensor), zeros(X.rows))

    def push(tensor, X):
        return transfer([a.T for a in tensor], X)

    assert transfer(A, eye(4)) == eye(4)
    assert push(A, rho) == rho
    assert any(K*P != P*K for K in A)
    for a, b in product(range(4), repeat=2):
        X = zeros(4)
        X[a, b] = 1
        assert transfer(A, transfer(A, X)) == (rho*X).trace()*eye(4)

    lam = (4*p+1+t)/8
    left = diag(1, p/(2*lam-Q(1, 2)))
    right = U.T*rho*U*left
    Z = (right*left).trace()
    assert transfer(B, left) == lam*left
    assert push(B, right) == lam*right
    assert 1-4*tau < lam < 1 and Z > Q(1, 2)
    assert Z >= 2*right.trace()-1
    # Test the trajectory estimate on a word of three physical sites.
    words = list(product(range(4), repeat=3))

    def word(tensor, abc):
        i, j, k = abc
        return tensor[k]*tensor[j]*tensor[i]

    def internal(abc):
        i, j, k = abc
        return A[k]*P*A[j]*P*A[i]

    errors = [word(A, s)-internal(s) for s in words]
    loss = sum((rho*e.T*e).trace() for e in errors).expand()
    assert 0 < loss <= 2*tau

    # The appended bit at site 1 and emitted bit at site 3 form a pure pair.
    def penalty(tensor, r, l):
        ans = 0
        for first, middle, last in product(range(2), range(4), range(2)):
            op = lambda b, c: word(tensor, (2*first+b, middle, 2*c+last))
            for a in [op(0, 1), op(1, 0),
                      sqrt(1-p)*op(0, 0)-sqrt(p)*op(1, 1)]:
                ans += (r*a.T*l*a).trace()
        return simplify(ans)

    assert penalty(A, rho, eye(4)) == 0
    err = penalty(B, right, left)/(Z*lam**3)
    assert 0 < err <= 8*tau/(1-4*tau)**3
    print("Two-step mixing and noncommuting compression checked at", lam)


def moment(M, S):
    """Real signed pairing polynomial, omitting the common power of -i."""
    if not S:
        return 1
    return sum((-1)**(k-1)*M[S[0], S[k]]*moment(M, S[1:k]+S[k+1:])
               for k in range(1, len(S)))


def covariance():
    # One isolated Majorana in each half. Leave its cross link intact.
    a = Matrix([[0, 3, 0, 0], [-3, 0, 2, 0],
                [0, -2, 0, 0], [0, 0, 0, 0]])/11
    M = diag(-a, a)
    M[3, 7], M[7, 3] = 1, -1
    sets = [S for k in (0, 2, 4) for S in combinations(range(4), k)]
    for S, U in product(sets, repeat=2):
        T = tuple(4+i for i in U)
        assert moment(M, S+T) == moment(M, S)*moment(M, T)
    assert moment(M, (3, 7)) == 1
    # Add two cross links. Check the signed derivative in every entry,
    # for every even monomial including order eight.
    M[1, 4], M[4, 1] = Q(1, 7), -Q(1, 7)
    M[0, 5], M[5, 0] = Q(1, 5), -Q(1, 5)
    for i, j in combinations(range(8), 2):
        N = M.copy()
        N[i, j] += Q(1, 13)
        N[j, i] -= Q(1, 13)
        for k in (0, 2, 4, 6, 8):
            for S in combinations(range(8), k):
                diff = 13*(moment(N, S)-moment(M, S))
                if i in S and j in S:
                    sign = (-1)**(S.index(j)-S.index(i)-1)
                    expected = sign*moment(M, tuple(x for x in S if x not in (i, j)))
                else:
                    expected = 0
                assert diff == expected
    print("Parity factorization and 3584 signed covariance variations checked.")


if __name__ == "__main__":
    shift_register()
    covariance()
