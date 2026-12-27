"""Exact mask and fee tests for two-users.tex, on binary linear strings."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache

U = Q(1, 2**14)
P, B = Q(3, 4), Q(1, 4)
K = U+(1-2*U)*B
bits = tuple(product((0, 1), repeat=2))


@lru_cache(None)
def rank(cells):
    span = {0}
    for cell in cells:
        span |= {s ^ cell for s in span}
    return len(span).bit_length()-1


def observe(cells, mask):
    return tuple(a for a, keep in zip(cells, mask) if keep)


@lru_cache(None)
def samples(ps):
    result = []
    for mask in product((0, 1), repeat=4):
        p = Q(1)
        for bit, chance in zip(mask, ps):
            p *= chance if bit else 1-chance
        result.append((mask, p))
    return result


def masks():
    step = U/64
    count = 0
    for cells in [(1, 2, 2, 1), (1, 1, 2, 2), (1, 2, 4, 8),
                  (1, 2, 3, 4), (1, 2, 3, 3), (0,)*4]:
        x, y = cells[:2], cells[2:]
        for v in ((0, 0), (step, 2*step)):
            u = v[::-1]
            for i, j in product(bits, repeat=2):
                rows, cols = observe(x, i), observe(y, j)
                a = rank(rows + cols)
                h = rank(cols)
                dy, e = 2-rank(y), rank(cells)-rank(x)
                c = 2*B+(P-B)*sum(j)
                T = U*(a-e)+(1-2*U)*(a-B*h)+U*(c-dy)
                L = U*sum(i)+K*sum(j)-U*c
                base = Q(0)
                price = sum(P*t-t*t/2 for t in observe(u, i))
                price += sum(U*t-t*t/2 for t, y0 in zip(v, j) if not y0)
                assert 0 <= 1+L-price <= 2
                for perturb in (0, 1):
                    p = tuple(1-U+perturb*t if z else U for t, z in zip(u, i))
                    q = tuple(P if z else B+perturb*t for t, z in zip(v, j))
                    charged = sum(w*rank(observe(cells, mask))
                                  for mask, w in samples(p+q))
                    if not perturb:
                        base = charged-T
                        assert base >= 0
                    else:
                        loss = 2*step*(sum(i)+sum(j)-a+dy)
                        assert charged >= T+price+base/4-loss
                        if cells == (1, 2, 2, 1) and i == tuple(1-z for z in j[::-1]):
                            assert a-charged+price-L == 0
                count += 1
    print("binary linear mask and label cases:", count)


def walsh():
    for r in range(1, 7):
        n = 1 << r
        def entry(i, j):
            return (-1)**((i & 1)+(j & 1)+((i & j) >> 1).bit_count())
        for i in range(n):
            assert sum(entry(i, j) for j in range(n)) == 0
            for k in range(n):
                assert sum(entry(i, j)*entry(k, j) for j in range(n)) == (
                    n if k == i else -n if k == (i ^ 1) else 0)
    print("balanced Walsh matrices:", 6)


if __name__ == "__main__":
    masks()
    walsh()
