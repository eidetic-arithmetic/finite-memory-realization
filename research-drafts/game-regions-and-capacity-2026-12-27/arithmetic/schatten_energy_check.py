"""Finite numerical diagnostics; the graph and martingale estimates are proved in the text."""
import numpy as np
from scipy.integrate import quad_vec

rng = np.random.default_rng(20261227)

def random_matrix(d):
    return rng.normal(size=(d,d)) + 1j*rng.normal(size=(d,d))

def obstacle():
    n = 0
    for d in (2,3,5,9):
        for k in range(1,d+1):
            for lam in (.03,.5,2.,8.):
                x = random_matrix(d)
                y = random_matrix(d)[:,:k] @ random_matrix(d)[:k,:]
                sv = np.linalg.svd(x+y,compute_uv=False)
                lhs = np.minimum(lam*lam,sv*sv).sum()
                assert lhs <= k*lam*lam + np.linalg.norm(x)**2 + 1e-9
                n += 1
    return n

def resolvents():
    n = 5
    B = np.array([[0,1,2,0,0],[1,0,3,0,1],[2,3,0,1,0],
                  [0,0,1,0,4],[0,1,0,4,0]],float)
    D = B/3
    pi0 = np.array([1,2,3,4,5.])
    m0 = pi0.sum()
    lap = np.diag(B.sum(1))-B
    def matrices(pi):
        L = lap / pi[:,None]
        def R(t):
            return np.linalg.solve(np.eye(n)+t*L,np.eye(n))
        return R
    def weights(pi):
        R = matrices(pi)
        def integrand(t):
            a = R(t) @ R(t)
            s = np.sqrt(np.maximum(a,0))
            return ((s[:,None,:]-s[None,:,:])**2).sum(2)
        w,_ = quad_vec(integrand,0,np.inf,epsabs=1e-8,epsrel=1e-8)
        assert (B*w).sum()/2 <= pi.sum()*np.log(n)/4 + 1e-7
        return w
    pi = 2*pi0
    for i in range(80):
        w = weights(pi)
        v = ((B+D)*w).sum(1)
        nxt = pi0 + m0*v/v.sum()
        if np.linalg.norm(nxt-pi)<1e-7:
            pi = nxt
            break
        pi = (pi+nxt)/2
    assert i < 79
    w = weights(pi)
    v = ((B+D)*w).sum(1)
    assert np.max(v/pi) <= 2*np.log(n)
    R = matrices(pi)
    count = 0
    for t,s in ((0.2,0.5),(0.5,2.),(2.,9.)):
        U = (t/s)*np.eye(n)+(1-t/s)*R(s)
        assert np.allclose(R(t)@U,R(s))
        assert np.allclose(R(t)@R(t)@U@U,R(s)@R(s))
        count += 1
    # Finite multiscale Cauchy--Schwarz in matrix order.
    times = 2.**np.arange(-6,7)
    Ks = [R(t)@R(t) for t in times]
    for d in (2,4,8):
        g = np.array([[random_matrix(d) for _ in range(n)] for t in times])
        F = sum(np.sqrt(t)*np.einsum('xy,yab->xab',K,z) for t,K,z in zip(times,Ks,g))
        S = sum(np.einsum('xy,yab->xab',K,z.conj().transpose(0,2,1)@z) for K,z in zip(Ks,g))
        for x in range(n):
            for y in range(x):
                A = F[x]-F[y]
                assert np.linalg.eigvalsh(4*w[x,y]*(S[x]+S[y])-A.conj().T@A).min() >= -1e-8
                count+=1
    return count, i+1, float(np.max(v/pi))

if __name__ == '__main__':
    print('Obstacle rank-perturbation cases:', obstacle())
    c,i,ratio = resolvents()
    print('Resolvent and operator-order cases:',c)
    print('Fixed-point iterations:',i,'maximum incidence ratio:',round(ratio,8))
