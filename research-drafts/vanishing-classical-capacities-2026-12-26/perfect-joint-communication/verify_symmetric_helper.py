"""Two split-prime certificates for a five-input self-complementary helper."""
from itertools import product, combinations
from verify_explicit import G, echelon, residue, modrank, dot

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def row(t):
    return [pow(t, i, 13) for i in range(5)]


def choose(left5, right5, left13, right13):
    """Solve for z in Z[i] with these residues of bar z and z."""
    def solve(a, b):
        return next(t for t in range(-32, 33) if t % 5 == a % 5 and t % 13 == b % 13)

    z = G(solve((left5+right5)*3, (left13+right13)*7),
          solve((right5-left5)*4, (right13-left13)*4))
    assert (z.bar().red(5, 2), z.red(5, 2)) == (left5, right5)
    assert (z.bar().red(13, 5), z.red(13, 5)) == (left13, right13)
    return z


def frame():
    blocks = []
    for a, b in product(range(2), repeat=2):
        s = 2*a+b
        L = [row(2*s), [0]*5, row(2*s+1)]
        R = [row(3*s+j) for j in range(3)]
        W = [[choose(int(k == 2*a+j), int(k == 2*b+j), L[j][k], R[j][k])
              for k in range(5)] for j in range(3)]
        blocks.append(W)
    return blocks


def test_graph():
    blocks = frame()
    # The two output axes have the same dimension and are interchanged by swap.
    tensor = [[[G(0)]*5 for _ in range(8)] for _ in range(8)]
    for a, b in product(range(8), repeat=2):
        if a//2 == b//2:
            tensor[a][b] = blocks[a//2][a % 2+b % 2]
    assert all(tensor[i][j] == tensor[j][i] for i, j in product(range(8), repeat=2))
    assert len(echelon(sum(tensor, []))) == 5
    graph = []
    for a, b in product(range(8), repeat=2):
        # Directly form V^dagger (|a><b| tensor I) V, without normalization.
        M = [sum(tensor[a][k][c].bar()*tensor[b][k][d] for k in range(8))
             for c, d in product(range(5), repeat=2)]
        if a//2 != b//2:
            assert not any(M)
        else:
            graph.append(M)
    assert len(graph) == len(echelon(graph)) == 16
    # Lexicographic ordering within each 2-by-2 flag.
    F = residue(graph, 5, 2)
    assert modrank(F, 5) == 16
    for s, a, b in product(range(4), range(2), range(2)):
        i, j = 2*(s//2)+a, 2*(s % 2)+b
        assert F[4*s+2*a+b] == [int((x, y) in [(i, j), (i+1, j+1)])
                               for x, y in product(range(5), repeat=2)]
    for k in range(9):
        curve = [(-1)**j*int(4+i-j == k) for i, j in product(range(5), repeat=2)]
        assert all(dot(M, curve) % 5 == 0 for M in F)
    P = residue(graph, 13, 5)
    assert (5**2+1) % 13 == 0
    for s, a, b in product(range(4), range(2), range(2)):
        left = row(2*s+a)
        right = row(3*s+a+b)
        assert P[4*s+2*a+b] == [x*y % 13 for x in left for y in right]
    assert all(modrank([row(i) for i in five], 13) == 5 for five in combinations(range(12), 5))
    # Check every possible subset of left evaluations which could survive.
    cases = 0
    for n in range(4, 9):
        for survivors in combinations(range(8), n):
            neighbours = {3*(k//2)+(k % 2)+b for k in survivors for b in (0, 1)}
            assert len(neighbours) >= 6
            cases += 1
    print(f"Swap symmetry, rank 5, rank 16, the mod-5 curve and {cases} mod-13 cases passed.")


if __name__ == "__main__":
    test_graph()
