"""Exact finite checks of the rank recursion in squashing-memory.tex."""
from itertools import product
from sympy import Matrix, Rational as Q, eye, zeros, diag, symbols


def ortho(n, k):
    v = Matrix([((k+1)*j + k*k + j*j) % 7 - 3 for j in range(1, n+1)])
    if v.norm() == 0:
        v[0] = 1
    result = eye(n) - 2*v*v.T/(v.T*v)[0]
    assert result.T*result == eye(n)
    return result


def total(items):
    items = list(items)
    return sum(items, zeros(*items[0].shape))


def square_norm(a):
    return (a*a.T).trace()


def positive_reduction(d, n):
    # Rectangular matrices of shape n by n+1 with rational SVD.
    m, a = [], []
    for i in range(d):
        left, right = ortho(n, i+2), ortho(n+1, i+6)
        s = diag(*[Q(1+(i+j) % 5, 7) for j in range(n)])
        m.append(left * s * right[:, :n].T)
        a.append(diag(left*s*left.T, right[:, :n]*s*right[:, :n].T))
    for i, j in product(range(d), repeat=2):
        assert (a[i] * a[j]).trace() >= 2 * abs((m[i] * m[j].T).trace())
    u = Matrix.vstack(*m)
    p = total(x*x for x in a)
    assert p == diag(total(x*x.T for x in m), u.T*u)
    assert p.trace() == 2 * square_norm(u)


def kernel_and_cut(d, n):
    # Construct the first floor(n/d)+1 eigenvectors and a kernel vector
    # without approximating or diagonalizing the possibly singular Gram.
    frames = [ortho(n, i+n) for i in range(d)]
    a = [o*diag(*[Q(n-j+i+1, n*d) for j in range(n)])*o.T
         for i, o in enumerate(frames)]
    t = total(x*x for x in a)
    w = Matrix.vstack(*a)
    assert w.T*w == t
    y = w*w.T
    h, k = n//d, n//d+1
    r = diag(*[o[:, :k] for o in frames])
    assert r.shape == (d*n, d*k) and r.cols > n
    v = r * (w.T*r).nullspace()[0]
    assert y*v == zeros(n*d, 1)
    proj = v*v.T/(v.T*v)[0]
    x = Q(1, 19)
    assert proj*proj == proj and proj.trace() == 1
    # The only changed eigenvalue is 0 -> x.
    z = symbols("z")
    new = (y+x*proj).charpoly(z).as_expr()
    old = t.charpoly(z).as_expr()
    assert (new-old*z**(n*d-n-1)*(z-x)).expand() == 0
    blocks = [proj[i*n:(i+1)*n, i*n:(i+1)*n] for i in range(d)]
    assert total(blocks).trace() == 1
    assert sum(proj[i*n:(i+1)*n, j*n:(j+1)*n].trace()
               for i, j in product(range(d), repeat=2) if i != j) >= -1
    if h == 0:
        return
    # The projection inequalities hold even for a non-spectral cut.
    p = frames[-1][:, :h] * frames[-1][:, :h].T
    b = [p*u*p for u in a]
    t_cut = total(u*u for u in b)
    loss = (t-t_cut).trace()
    tail = ((eye(n)-p)*t).trace()
    assert tail <= loss <= 2*tail
    assert loss == sum(square_norm(u-v) for u, v in zip(a, b))
    assert p*t*p-t_cut == total(p*u*(eye(n)-p)*u*p for u in a)
    delta = sum((a[i]*a[j]-b[i]*b[j]).trace()
                for i, j in product(range(d), repeat=2) if i != j)
    assert abs(delta) <= (d-1)*loss


if __name__ == "__main__":
    count = 0
    for d in (2, 3, 4):
        for n in range(1, 7):
            positive_reduction(d, n)
            kernel_and_cut(d, n)
            count += 1
    print("Rational positive reductions, kernel insertions and cuts:", count)
