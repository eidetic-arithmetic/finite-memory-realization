"""Finite identities for two-user unicast zero-error lower bound.

The decoded word structure proves injectivity for all data arrays and pads
without enumerating all their bits. Enumerate all control pairs on two
or three vertices, one generator, a query for it and for its inverse.
"""
from itertools import permutations, product


def slots(digit, label, h):
    b, c = digit
    return {(c, x) for x in range(h * b)} | {(1-c, x) for x in range(label)}


def check(n=2):
    images = list(permutations(range(n)))
    values = list(product((0, 1), repeat=2))
    control_words = list(product(values, repeat=n))
    tests = []
    labels = set()
    for action in images:
        inverse = tuple(action.index(v) for v in range(n))
        for source in control_words:
            color = tuple((source[v][0], v) for v in range(n))
            row = [(color[action[v]], color[v]) for v in range(n)]
            col = [(color[v], color[inverse[v]]) for v in range(n)]
            assert all(row[v] == col[action[v]] for v in range(n))
            labels.update(row)
            labels.update(col)
            tests.append((action, inverse, source, row, col))
    codes = {label: i+1 for i, label in enumerate(sorted(labels))}
    h = len(codes)+1
    base = 2*h
    variable = 0
    for action, inverse, source, row, col in tests:
        paired = tuple(source[inverse[v]] for v in range(n))
        I = [slots(s, codes[t], h) for s,t in zip(source,row)]
        J = [slots(s, codes[t], h) for s,t in zip(paired,col)]
        for i in range(n):
            assert I[i] == J[action[i]]
        lengths = [base+len(x)-len(y) for x,y in zip(I,J)]
        assert min(lengths) >= 0 and max(lengths) <= 2*base
        assert sum(lengths) == n*base
        variable += len(set(lengths)) > 1
        data = tuple(range(n*base))
        encoded = []
        cursor = 0
        for width in lengths:
            encoded.append(data[cursor:cursor+width]+(-1,)*(2*base-width))
            cursor += width
        decoded = tuple(token for word,width in zip(encoded,lengths)
                        for token in word[:width])
        assert decoded == data
        # Send a symbolic tuple tagged by its original location.
        X = [{(chain, x): (v,chain,x) for chain in range(2)
              for x in range(h)} for v in range(n)]
        Y = [X[inverse[v]] for v in range(n)]
        for v in range(n):
            selected = {p:Y[action[v]][p] for p in J[action[v]]}
            assert selected == {p:X[v][p] for p in I[v]}
    print(f'{len(tests)} exact control words including {variable} with variable widths; h={h}')


if __name__ == '__main__':
    check()
    check(3)
