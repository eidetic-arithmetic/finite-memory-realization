"""Verify all window endpoints and sample packings in stability.tex, Sections 4–6.

The earliest and latest vertex counts suffice in a window. Adding a vertex
preserves a feasible tree and increases cost. A connected witness is checked
by filling a Prüfer word from the free ports, not by calling the budget formula.
"""
from collections import Counter


def pack(n, width):
    blocks, extra = divmod(n, width)
    return (width,)*blocks + ((extra,) if extra else ())


def check(p, m, tally):
    r = p-1
    t = -(-(m-2)//(r-1))
    b = 2*m if m <= 4 else m+max(t, 3)
    d = max(b, 2*p+(m >= p))
    h = max(d, m+r+t)
    c = m*p+t
    assert m+1 <= d <= h <= c and p+1 <= d

    def use(budget, j, factors, extra=0):
        assert len(factors) <= j and sum(factors)+j+extra <= budget
        slots = factors+(0,)*(j-len(factors))
        if j == 1:
            assert slots[0] <= p
            if extra:
                use(budget, 2, factors, extra-1)
        else:
            need = j-2
            for spent in slots:
                assert 0 <= spent < p
                need -= min(need, p-spent-1)
            assert not need
        tally["windows"] += 1

    def split(budget, j, k, partners, extra=0):
        use(budget, j, (k,)+partners, extra)
        use(budget, j, (k-1, 1)+partners, extra)

    # Arbitrary dependence. Each of the k marks spends the maximum r.
    for k in range(1, m+1):
        first = 1 if k == 1 else k-(-(k-2)//(r-1))
        use(c, first, (r,)*k, m-k)
        if k >= 3:
            assert (first-1)*(r-1)+2 < k*r

    # All terms of each four-vertex square, including the mixed product.
    for k in range(2, r+1):
        budget = d if k < r else max(d, 2*r+4)
        split(budget, 4, k, (k,))
        use(budget, 4, (k-1, 1, k-1, 1))

    if m <= 2*r-1:
        j = 3 if m <= r else 4
        for k in range(1, m+1):
            blocks = pack(k, r-1)
            assert len(blocks) < j
            use(d, j, blocks, m-k)
            for a in range(2, min(k, r-1)+1):
                split(d, j, a, pack(k-a, r-1), m-k)
        if m <= r:
            use(d, 2, (r, r))
        else:
            use(d, 3, (r, r))
            use(d, 3, (r, 1, r-1))
            for k in range(2, r):
                use(d, 3, (r-1, k, r+1-k))
                use(d, 3, (r, k-1, r+1-k))
    else:
        j = max(3, t)
        for k in range(1, m+1):
            use(d, j, pack(k, r), m-k)
        if d < 2*r+4:
            assert (m, d) == (2*r, 2*r+3) and r >= 3 and h > d
            split(d, 3, r, (r,))
            use(d, 3, (r-1, r-1, 2))
            use(d+1, 3, (r, r-1, 2))
            tally["fourth root"] += 1

    if m <= r+1:
        assert h == d
        for k in range(2, r+1):
            for ell in range(m):
                split(d, 3, k, pack(ell, r), m-1-ell)
    else:
        for k in range(2, r):
            for ell in range(m):
                split(h, t+2, k, pack(ell, r), m-1-ell)
        for k in range(1, m+1):
            use(h, r+t, pack(k, r-1), m-k)
        for ell in range(m):
            if ell <= t*(r-1):
                use(h, t+1, (r,)+pack(ell, r-1), m-1-ell)
            else:
                assert ell == m-1 == t*(r-1)+1 and r+ell >= 2*r+1
                use(h, t+1, (r, r)+(r-1,)*(t-1))
                tally["pair forced"] += 1

    if h > d:
        # Least possible cost with a changed top block and m-1 more samples.
        n = r+m-1
        price = min(j+n for j in range(2, m+1)
                    if min(j*r, j*(p-2)+2) >= n)
        assert price == h
        use(h, price-n, (r,)+pack(m-1, r))
        tally["nonlinear"] += 1
    tally["parameters"] += 1


if __name__ == "__main__":
    counts = Counter()
    for p in range(3, 19):
        for m in range(2, 65):
            check(p, m, counts)
    print(dict(counts))
