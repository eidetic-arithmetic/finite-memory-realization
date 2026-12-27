"""Exact finite tests for critical-memory.tex. No floating-point tolerance."""
from itertools import combinations, product
from math import comb, prod

from sympy import Matrix, Rational as Q, diag, eye, zeros


def units(n, site):
    # Occupation Jordan-Wigner conventions with bit 0 as first site.
    a = zeros(1 << n)
    for t in range(1 << n):
        if (t >> site) & 1:
            a[t ^ (1 << site), t] = (-1) ** ((t % (1 << site)).bit_count())
    return {(0, 0): a*a.T, (0, 1): a, (1, 0): a.T, (1, 1): a.T*a}


def check_batch(n, sites):
    d = 1 << n
    ident, zero = eye(d), zeros(d)
    k = [units(n, j) for j in range(n)]
    bits = list(product([0, 1], repeat=len(sites)))
    spectators = sorted(set(range(n)) - set(sites))
    scales = [2 + j for j in range(n)]  # exp(omega_j/2)

    def root(x):
        return prod(Q(1, scales[i])**b for i, b in zip(sites, x))

    root_thermal = diag(*[prod(Q(1, scales[j])**((t >> j) & 1)
                               for j in range(n)) for t in range(d)])
    thermal = root_thermal**2
    for j in range(n):
        for x, y in product([0, 1], repeat=2):
            u = k[j][y, x]
            w = Q(scales[j])**(y-x)
            assert u*root_thermal == w*root_thermal*u
            for i in range(j):
                for t, v in product([0, 1], repeat=2):
                    earlier = k[i][v, t]
                    assert u*earlier == (-1)**((x+y)*(t+v)) * earlier*u

    # A full-support rational witness for the signed identity.
    z = Matrix(d, d, lambda i, j: ((i+2)*(3*j+1)+i*i-j) % 13 - 5)
    sample = z*z.T+ident
    witness = Matrix([j+1 for j in range(d)])
    reflection = ident-2*witness*witness.T/(witness.T*witness)[0]
    assert reflection**2 == ident
    random_units = [k[j] if j % 2 == 0 else
                    {r: reflection*u*reflection for r, u in k[j].items()}
                    for j in range(n)]
    eta = Q(1, 71)

    def word(systems, y, x, noise=False):
        t = ident
        for j, a, b in zip(sites, y, x):
            u = systems[j][a, b]
            if noise:
                # Each perturbation has norm eta.
                u = u + (-1)**(a + b + j)*eta*reflection
            t = u*t
        return t

    for systems in (k, random_units):
        for y in bits:
            terms = [word(systems, y, x) for x in bits]
            assert sum((u.T*u for u in terms), zero) == ident
        for x in bits:
            terms = [word(systems, y, x) for y in bits]
            assert sum((u*u.T for u in terms), zero) == ident
            noisy = [word(systems, y, x, noise=True) for y in bits]
            excess = (1 + 2*eta)**(2*len(sites))*ident
            assert (excess-sum((u*u.T for u in noisy), zero)).is_positive_definite

    for y in bits:
        out = zero
        for x in bits:
            u = word(k, y, x)
            assert u*root_thermal == (root(x)/root(y))*root_thermal*u
            out += u*sample*u.T
        for j in spectators:
            b = k[j][0, 1]
            odds = scales[j]**2
            before = sample*b-odds*b*sample
            signed = zero
            for x in bits:
                u = word(k, y, x)
                signed += (-1)**(sum(x)+sum(y))*(u*before*u.T)
            assert out*b-odds*b*out == signed
            assert signed != zero
        for j, bit in zip(sites, y):
            assert k[j][bit, bit]*out == out

    # Count postselection with unequal single-site energies.
    partition = sum(root(x)**2 for x in bits)
    for count in range(len(sites)+1):
        ys = [y for y in bits if sum(y) == count]
        assert len(ys) == comb(len(sites), count)
        bound = partition / (len(ys)*min(root(y)**2 for y in ys))
        transfer = zero
        output = zero
        for y, x in product(ys, bits):
            u = word(k, y, x)
            transfer += (root(x)/root(y))**2*(u*u.T)
            output += u*thermal*u.T
        transfer /= len(ys)
        output /= len(ys)
        assert output == root_thermal*transfer*root_thermal
        assert output.trace() == thermal.trace()
        assert transfer.is_diagonal()
        assert max(transfer.diagonal()) == bound
        assert output.rank() == len(ys)*(1 << len(spectators))
    return len(bits)**2


def count_checks():
    checks = 0
    for m in range(1, 13):
        for offset in [1, 2]:
            energies = [offset+2*j for j in range(m)]
            # Compare every cutoff and every occupation number with the
            # bivariate generating polynomial, including both lattice offsets.
            table = {(0, 0): 1}
            for e in energies:
                nxt = dict(table)
                for (total, n), v in table.items():
                    key = total+e, n+1
                    nxt[key] = nxt.get(key, 0) + v
                table = nxt
            direct = {}
            for n in range(m+1):
                for subset in combinations(energies, n):
                    key = sum(subset), n
                    direct[key] = direct.get(key, 0)+1
            assert direct == table
            for n in range(m+1):
                assert sum(v for (e, k), v in table.items() if k == n) == comb(m, n)
            for x in [Q(1, 2), Q(2, 3), Q(3, 5)]:
                assert sum(v*x**e for (e, k), v in table.items()) == prod(
                    1+x**e for e in energies)
            checks += len(table)
    return checks


if __name__ == "__main__":
    words = sum(check_batch(3, sites) for sites in ((0, 1), (2, 0), (1, 2), (2, 1, 0)))
    print("Exact reset words:", words)
    print("Exact occupation cells:", count_checks())
