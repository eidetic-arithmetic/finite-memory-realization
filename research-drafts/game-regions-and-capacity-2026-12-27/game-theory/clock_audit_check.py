"""Independent exact finite tests for clock-audit.tex. Requires SymPy."""
from itertools import product
from sympy import Matrix, Rational as Q, diag, eye, trace, zeros


def norm_sq(a):
    return trace(a.T * a)


def periodic_clock():
    # Two active domains, six zero domains. Ranges overlap nontrivially.
    b = 8
    I = eye(2)
    zero = zeros(2)
    W = [diag(1, 0), Matrix([[0, Q(3, 5)], [0, Q(4, 5)]])]
    assert sum((w.T*w for w in W), zero) == I

    def step(X):
        return sum((w*X*w.T for w in W), zero)/b

    # Geometric series on matrix space, keeping both off-diagonals.
    transition = Matrix.hstack(*(step(eye(4)[:, k].reshape(2, 2)).reshape(4, 1)
                                  for k in range(4)))
    root = I - step(I)
    assert step(root)*root != root*step(root)
    S = Matrix([[4, 1], [1, 3]])
    count = above = below = 0
    for period in range(1, 7):
        first = ((eye(4) - transition**period).inv()*root.reshape(4, 1)).reshape(2, 2)
        E = [first]
        for i in range(1, period):
            E.append(step(E[-1]))
        assert sum(E, zero) == I and step(E[-1]) + root == E[0]
        assert all(e.det() >= 0 and trace(e) > 0 for e in E)
        for v in product((0, 1), repeat=period):
            h = [sum(Q(v[(t+j) % period], b**j) for j in range(period))
                 / (1-Q(1, b**period)) for t in range(period)]
            g = [h[(t+1) % period] - h[0] for t in range(period)]
            y = (1-Q(1, b))*h[0]
            assert -g[0]/b == v[0]-y
            assert all(g[i-1]-g[i]/b == v[i]-y for i in range(1, period))
            R = sum((a*e for a, e in zip(v, E)), zero)
            G = sum((a*e for a, e in zip(g, E)), zero)
            flux = step(G) - G/b
            assert R - flux == y*I and trace(flux) == 0
            excess = trace(S**2*R) - y*trace(S**2)
            assert excess == trace(S**2*flux)
            above += int(bool(excess > 0))
            below += int(bool(excess < 0))
            count += 1
    assert above == below and above > 0
    print(f"{count} periodic payments, {above} raw gains, {below} losses.")


def cuts():
    D = diag(0, Q(1, 8), Q(1, 8), Q(2, 5), Q(3, 4))
    X = Matrix(5, 5, lambda i, j: int(j == (i+1) % 5))
    defect = X*D - D*X + eye(5)
    total = comm = errors = lo = 0
    for hi in sorted(set(D.diagonal()) - {0}):
        P = diag(*(int(bool(d >= hi)) for d in D.diagonal()))
        width = hi**2-lo**2
        total += width*trace(P)
        comm += width*norm_sq(X*P-P*X)
        errors += width*norm_sq(defect*P)
        lo = hi
    assert total == trace(D**2)
    assert errors == norm_sq(defect*D)
    assert comm == sum(abs(D[i, i]**2-D[j, j]**2)*X[i, j]**2
                       for i in range(5) for j in range(5))
    assert comm**2 <= 4*total*norm_sq(D*X-X*D)
    print("Layer-cake identities with a zero and a repeated eigenvalue passed.")


def tilt():
    for n in range(2, 9):
        X = Matrix(n, n, lambda i, j: int(i == (j+1) % n))
        for r in range(1, n):
            A = diag(*([1]*r + [0]*(n-r)))
            y = Q(r, n)
            B = A-y*eye(n)
            v = trace(B*B)/n
            assert v == y*(1-y)
            for C in (1, 10, 10**9):
                t = Q(1, 32*C)
                T = eye(n)+t*B
                gain = trace(T**2*B)/n
                assert gain == 2*t*v + t**2*trace(B**3)/n
                assert gain > C*norm_sq(T*X-X*T)/n
    print("Projection tilts defeat the three sample penalties in every tested rank.")


def inverse():
    # In the missing-relation variant, the linear equation for
    # L=(I-u^{-1}u)/2 alone would allow L=I.
    I = eye(2)
    u, inverse_letter = I, -I
    word = inverse_letter*u
    assert (I-word)/2 == I and (I-u.T*u)/2 == zeros(2)
    assert inverse_letter*u != I and u*inverse_letter != I
    print("A free inverse symbol gives a spurious readout.")


if __name__ == "__main__":
    periodic_clock()
    cuts()
    tilt()
    inverse()
