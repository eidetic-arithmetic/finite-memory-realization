"""Exact small checks for Sign-Averages.md, independent of the asymptotic gate."""

from itertools import product
from math import prod

# Four observations, eigenvalues +1,-1,0,0. Multiply likelihoods by 2**k.
k = 3
words = range(1 << k)
observations = list(product([1, -1, 0, 0], repeat=k))
likelihood = [[prod(2 + (-1)**(x >> i & 1) * y[i] for i in range(k))
               for y in observations] for x in words]
for row in likelihood:
    assert sum(row) == 8**k
for col in zip(*likelihood):
    assert sum(col) == len(words) * 2**k


def sign(v, s):
    return (-1)**bin(v & s).count("1")


# One averaging row g. Check every shift. Use tz=1/6 in B, scaled by 6**k.
total = 0
for g in words:
    kernel = [v for v in words if sign(v, g) == 1]
    total += sum(6**(k - bin(v).count("1")) for v in kernel if v)
    for s in words:
        for j, y in enumerate(observations):
            via_kernel = sum(sign(v, s) * prod(
                y[i] if v >> i & 1 else 2 for i in range(k)) for v in kernel)
            assert 2 * via_kernel == likelihood[s][j] + likelihood[g ^ s][j]
assert 2 * total == len(words) * (7**k - 6**k)

# Two message bits. Include rank-deficient matrices and count ties as errors.
rivals = [[0] * len(observations) for _ in range(3)]
for g, h in product(words, repeat=2):
    table = [likelihood[x] for x in (0, g, h, g ^ h)]
    for r, row in zip(rivals, table[1:]):
        for j, value in enumerate(row):
            r[j] += value
    success = [0] * 4
    for col in zip(*table):
        accept = [i for i, value in enumerate(col) if value > 2**k]
        if len(accept) == 1:
            a, = accept
            success[a] += col[a]
    assert len(set(success)) == 1
for row in rivals:
    assert set(row) == {len(words)**2 * 2**k}
print("64 matrices, 64 observations, all shifts and all messages passed")
