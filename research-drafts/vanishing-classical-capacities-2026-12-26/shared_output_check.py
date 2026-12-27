"""Exact small examples for shared-output.tex."""

from itertools import combinations, product


def dot(u, v):
    return (u & v).bit_count() & 1


def symplectic(x, y, a):
    low = (1 << a)-1
    return dot(x & low, y >> a) ^ dot(x >> a, y & low)


def span(columns):
    points = {0}
    for x in columns:
        points |= {v ^ x for v in points}
    return points


def point(x, columns):
    v = 0
    for index, column in enumerate(columns):
        if x >> index & 1:
            v ^= column
    return v


def check_system(factors, q, a):
    # Columns of the F_i embeddings in canonical symplectic coordinates.
    m = 2*q
    L = len(factors)
    r = m*L
    for f in factors:
        assert len(f) == m
        for i,j in product(range(m), repeat=2):
            assert symplectic(f[i],f[j],a) == (j == (i+q) % m)
    assert len(span(sum(factors, []))) == 1 << (2*a)

    # B_i J_q columns feed the prescribed off-diagonal blocks.
    key_columns = [f[(index+q) % m] for f in factors for index in range(m)]
    controls = []
    for j in range(r):
        h = 0
        for i in range(j):
            if i//m != j//m:
                h |= symplectic(key_columns[i],key_columns[j],a) << i
        controls.append((1 << j) | (h << r))
    for i,j in product(range(L), repeat=2):
        for u,v in product(range(1 << m), repeat=2):
            x, y = u << (m*i), v << (m*j)
            left = symplectic(point(x,controls),point(y,controls),r)
            right = symplectic(point(x,key_columns),point(y,key_columns),a)
            assert left == (right if i != j else 0)

    profile = {}
    for size in range(L+1):
        for group in combinations(range(L), size):
            cols = [v for i in group for v in factors[i]]
            fixed = span(cols)
            masks = [x for x in range(1 << (2*a))
                     if all(symplectic(x,y,a) == 0 for y in cols)]
            kept = {x for x in range(1 << (2*a))
                    if all(symplectic(x,y,a) == 0 for y in masks)}
            assert kept == fixed
            # The entropy of the orthogonal Bell mixture is log |masks|.
            info = 2*a-(len(masks).bit_length()-1)
            assert len(masks) == 1 << (2*a-info)
            assert len(fixed) == 1 << info
            profile[group] = info
    return profile


def threshold():
    # F_4 in the self-dual trace basis (alpha, alpha^2).
    # Multiplication by alpha exchanges the first basis vector with
    # the second and sends the second to their sum.
    mul = [[0,0], [1,2], [2,3], [3,1]]
    factors = []
    for x in range(4):
        u = [1 | (mul[x][0] << 2), 2 | (mul[x][1] << 2)]
        # Normalization: choose A with u^t A u=1 on (1,x).
        # The invertible matrix ((1,1),(1,0)) does this in char 2.
        v = [((1 << j) ^ mul[x][j] ^ (1 << (j+2))) << 4 for j in range(2)]
        factors.append(u+v)
    ranks = check_system(factors, 2, 4)
    for group, bits in ranks.items():
        assert bits == 4*min(2,len(group))


if __name__ == "__main__":
    # F_1+F_2 is three-dimensional and has nonzero radical.
    profile = check_system([[1,4], [1,12], [2,8]], 1, 2)
    assert profile[0,1] == 3
    profile = check_system([[1,2]]*4, 1, 1)
    assert all(size == 2 for group,size in profile.items() if group)
    threshold()
    print("shared-output: commutation, degenerate sums and threshold profiles passed")
