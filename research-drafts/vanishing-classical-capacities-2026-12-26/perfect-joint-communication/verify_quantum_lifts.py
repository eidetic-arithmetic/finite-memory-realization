"""Small checks for Quantum-Lifts.tex, using NumPy. No asymptotic claims."""
import itertools as it
import numpy as np

rng = np.random.default_rng(281226)
tol = 2e-9
pauli = [np.eye(2), np.array([[0,1],[1,0]]), np.diag([1,-1]),
         np.array([[0,-1j],[1j,0]])]
w = [np.kron(pauli[i%4], pauli[i//4]) for i in range(16)]
blocks = [{0,1,2,3}, {0,4,10,14}]
U = [set([0]), *blocks, set(range(16))]
assert len({a^b for a in blocks[0] for b in blocks[1]}) == 16


def symp(a,b):
    return (((a&5)&(b>>1)) ^ ((b&5)&(a>>1))).bit_count()%2


def perp(space):
    return {v for v in range(16) if all(not symp(v,x) for x in space)}


def rand(d):
    return rng.standard_normal(d)+1j*rng.standard_normal(d)


def entropy(rho):
    p = np.linalg.eigvalsh(rho)
    assert abs(p.sum()-1)<tol and min(p)>-tol
    p = p[p>1e-14]
    return -p @ np.log2(p)


def proj(rho, basis):
    return sum(np.trace(v @ rho)*v for v in basis)/len(rho)


def test_lift(vec):
    rho = np.outer(vec,vec.conj())
    def f(x,y):
        return 4-entropy(proj(rho,[np.kron(w[a],w[b].conj()) for a in x for b in y]))
    d = f(U[3],U[0])
    x = [f(g,U[0]) for g in blocks]
    R = sum(d-f(perp(g),U[0]) for g in blocks)
    assert R>=d-tol
    fs = [[f(g,t) for t in U] for g in blocks]
    for i,j in it.product(range(4),repeat=2):
        h = 2*(i.bit_count()+j.bit_count())-fs[0][i]-fs[1][j]+sum(x)
        D = 2*(i.bit_count()+j.bit_count()-2)
        assert 31*D <= 96*h+2*d-30*R+tol
        for k in range(2):
            side = blocks[k]
            other = U[[i,j][k]]
            assert abs(fs[k][[i,j][k]]-f(perp(side),perp(other))-
                       (np.log2(len(side)*len(other))-4)) < tol


for psi in [np.eye(4).ravel()/2, np.eye(16)[0], *[rand(16) for _ in range(20)]]:
    test_lift(psi/np.linalg.norm(psi))

# One block, s=6, m=1. Average the exact retained entropy and L2 norm.
ops = [np.kron(np.kron(pauli[a],pauli[b]),pauli[c])
       for a,b,c in it.product(range(4),repeat=3) if c&2]
p = 1 + 2.**(-2)
for j in range(60):
    x = rand((8,8))
    rho = x @ x.conj().T
    rho /= np.trace(rho)
    if j%2:
        rho = .999*np.eye(8)/8+.001*rho
    deficits = [3-entropy(proj(rho,[np.eye(8),v])) for v in ops]
    assert np.mean(deficits) <= (2-2/p)*(3-entropy(rho))+tol
    l2 = abs(np.trace(x)/8)**2+np.mean([abs(np.trace(v @ x)/8)**2 for v in ops])
    assert l2 <= np.mean(np.linalg.svd(x,compute_uv=False)**p)**(2/p)+tol

# Check the mixed-prime Gram factorization against subset enumeration.
primes = [2,3,5,2,3]
digits = [12,13,10,11,12]
masks = list(it.product([0,1],repeat=len(primes)))
f = np.array([float(p)**b for p,b in zip(primes,digits)])
weight = np.array([float(p)**(4-2*b) for p,b in zip(primes,digits)])
mat = np.ones((1,1))
for z,t in zip(f,weight):
    mat = np.kron(mat,[[1,np.sqrt(t*z)],[np.sqrt(t*z),t*z**1.5]])
for i,a in enumerate(masks):
    for j,b in enumerate(masks):
        expected = np.sqrt(np.prod(weight**(np.array(a)+b) * f**np.maximum(a,b)
                                   * f**(2*np.minimum(a,b))))
        assert np.isclose(mat[i,j],expected,rtol=1e-12,atol=0)
assert np.linalg.norm(mat,2) <= np.prod(1+weight*f/(1-weight*f**1.5))+tol
print("352 overlap cases, 60 field entropy and norm checks, 1024 mixed Gram entries passed")
