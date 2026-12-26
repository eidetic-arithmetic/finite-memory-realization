"""Three-letter construction. Run with python3 -B three_check.py.
Exact finite checks of physical branches vs projected maps and the
surviving-preparation and padding identities.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import re


def parameters(x):
    l = 1-x
    b = 1-7*x/8
    p = (1-3*x/4)/3
    d = x/p
    k = x/32
    m = l+d/2
    assert l < b < m and d < 4*x and b+2*k <= 3*p <= 2-m
    return l, b, p, d, k, m


def branches(x, source, read):
    """Independent nonnegative implementation. U and L are flags.
    Signed numbers ±1, ±2, ±3 refer to fresh, A-continuation and
    B-continuation live registers. read=None means no test yet.
    """
    l, b, p, d, k, m = parameters(x)
    s = 3*p-2*k-b
    if source == 'L':
        return ({1:k, 'L':1-k}, {'L':l}, {-1:k, 'U':3*p-k, 'L':2-l-3*p})
    if source == 'U':
        return ({1:k, 'U':k, 'L':1-2*k},
                {'U':b, 'L':l+d-b},
                {-1:k, 'U':s, 'L':2-l-d-3*p+b+k})
    a = {1:k, 2*source:k, 'L':1-2*k}
    branch = {'L':m-b}
    third = {-1:k, -2*source:k, 'U':s, 'L':2-m-3*p}
    if read is None:
        branch[3*source] = b
        third[-3*source] = b
    else:
        g = read if source == 1 else 1-read
        branch['U'] = b*g
        branch['L'] += b*(1-g)
        third['U'] += b*(1-g)
        third['L'] += b*g
    return a, branch, third


def projected(weights):
    assert all(value >= 0 for value in weights.values())
    mass = sum(weights.values())
    u = F(mass + weights.get('U', 0) - weights.get('L', 0), 2)
    return [mass, u] + [weights.get(i, 0)-weights.get(-i, 0) for i in (1,2,3)]


def check_branches():
    count = 0
    for x, source, read in product((F(1,11), F(1,100), F(1,5001)),
                                   ('L','U',-1,1),
                                   (None, F(0), F(1,101), F(2,3), F(1))):
        l, b, p, d, k, m = parameters(x)
        a1,b1,c1 = map(projected, branches(x, source, read))
        _, u, y, _, _ = projected({source:F(1)})
        assert a1 == [1, k*(F(1,2)+u), k, k*y, 0]
        psi = 0 if read is None else y*(read-F(1,2))
        assert b1 == [l+d*u, b*(u+psi), 0, 0, (b*y if read is None else 0)]
        assert [sum(t) for t in zip(a1,b1,c1)] == [3,3*p,0,0,0]
        count += 1
    print(count, "branch decompositions, including both test extremes")


def valid_from_fresh(body):
    """Successful binary string from one reset, including the final B."""
    return re.fullmatch(r"BAAB{1,2}A(?:B+A)*AAB", body) is not None


def control(state, bit):
    """Return updated control, or True/False when B reads.
    Remainders of data runs are unnecessary for this part.
    """
    transitions = {
        'fresh': ('failed', 'header1'),
        'header1': ('header2', False),
        'header2': ('selector', False),
        'selector': ('failed','first'),
        'first': ('block','second'),
        'second': ('block', False),
        'block': ('end1','run'),
        'run': ('block','run'),
        'end1': ('end2', False),
        'end2': ('failed', True),
        'failed': ('failed', False),
    }
    return transitions[state][bit == 'B']


def check_syntax():
    n = 0
    for length in range(1,15):
        for chars in product('AB', repeat=length):
            word = ''.join(chars)
            state = 'fresh'
            for j, letter in enumerate(word):
                state = control(state, letter)
                if isinstance(state, bool):
                    if j < length-1:
                        state = False
                    break
            assert (state is True) == valid_from_fresh(word)
            n += 1
    print(n, "control strings checked against the regular expression")


def run_letters(x, test, word, p):
    """Sum all unscaled positive A/B paths, retaining reset positions."""
    l, b, p0, d, k, m = parameters(x)
    assert p0 == p
    mass = {'U':p, 'L':1-p}
    successes = []
    for t, letter in enumerate(word):
        out = defaultdict(F)
        for key, weight in mass.items():
            if weight == 0:
                continue
            if letter == 'A':
                out[('fresh', t)] += k*weight
                if key == 'L':
                    out['L'] += (1-k)*weight
                else:
                    out['L'] += (1-2*k)*weight
                    new = 'U' if key == 'U' else (control(key[0], 'A'), key[1])
                    out[new] += k*weight
            elif key == 'L':
                out['L'] += l*weight
            elif key == 'U':
                out['U'] += b*weight
                out['L'] += (l+d-b)*weight
            else:
                nxt = control(key[0], 'B')
                out['L'] += (m-b)*weight
                if isinstance(nxt, bool):
                    g = test if nxt else 0
                    if nxt:
                        successes.append((key[1], t))
                    out['L'] += b*(1-g)*weight
                    out['U'] += b*g*weight
                else:
                    out[(nxt, key[1])] += b*weight
        assert all(prob >= 0 for prob in out.values())
        mass = out
    return mass, successes


def check_signal():
    n = 0
    x = F(1,16)
    l, b, p, d, k, m = parameters(x)
    for length in range(4):
        for selector, counts, N in product((1, 2), product((1,2,3), repeat=length),
                                            (1, 2, 7)):
            test = F(sum(counts) % 5, 4)
            if selector == 2:
                test = 1-test
            body = 'BAA'+'B'*selector+'A'+''.join('B'*r+'A' for r in counts)+'AA'
            word = 'A'*N+body+'BB'
            mass, successes = run_letters(x, test, word, p)
            assert successes == [(N-1, len(word)-2)]
            assert set(mass) <= {'L','U'}
            assert mass['U'] == k**body.count('A')*b**(body.count('B')+2)*(k*test+p*k**N)
            extended, _ = run_letters(x, test, word+'B'*5, p)
            assert sum(extended.values()) == (l**5*mass['L'] +
                (b**5+(l+d-b)*(b**5-l**5)/(b-l))*mass['U'])
            n += 1
    print(n, "unique reset positions, signal identities and terminal masses")


def check_pads():
    n = 0
    for M in range(2, 21):
        for t in range(M*(M+1), M*(M+1)+100):
            u = (t-1) % M+1
            runs = [M]*u
            runs[-1] += t-u*(M+1)
            assert min(runs) >= 1 and all(r % M == 0 for r in runs)
            assert len(runs) <= M and sum(runs)+len(runs) == t
            n += 1
    print(n, "neutral pads with bounded block counts")


if __name__ == '__main__':
    check_branches()
    check_syntax()
    check_signal()
    check_pads()
