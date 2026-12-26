"""Finite exact tests of the slope construction. Run python3 -B profiles_check.py."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product


def strings(n, a=()):
    if n == len(a):
        yield a
    else:
        for i in range(max(a, default=-1)+2):
            if not a or i != a[-1]:
                yield from strings(n, a+(i,))


def encode(labels):
    z = 1
    for count in labels:
        for _ in range(count):
            z = 2*z + 1
        z *= 2
    return z


def check_codes_and_collisions():
    codes = {}
    for n in range(1, 8):
        for levels in product(range(4), repeat=n):
            code = encode(levels)
            assert code not in codes
            assert bin(code)[3:] == ''.join('1'*j+'0' for j in levels)
            codes[code] = levels
    orders = 0
    for size in range(1, 6):
        for owners in strings(size):
            for n in range(2, 6):
                for labels in strings(n):
                    by_renaming = False
                    for selected in combinations(owners, n):
                        names = dict(zip(selected, labels))
                        by_renaming |= tuple(names[i] for i in selected) == labels
                    possible = False
                    for slots in combinations_with_replacement(range(size), n):
                        readers = [owners[i] for i in slots]
                        if all(readers[i] != readers[j] or labels[i] == labels[j]
                               for j in range(n) for i in range(j)):
                            assert all(i < j for i, j in zip(slots, slots[1:]))
                            possible = True
                    assert possible == by_renaming
                    orders += 1
    print(len(codes), "unique integer codes and", orders, "profile comparisons")


def check_cuts():
    cases = 0
    for k in range(1, 6):
        # First and last slot meeting each of the 2k vertices.
        for positions in combinations_with_replacement(range(k), 4*k):
            pairs = list(zip(positions[::2], positions[1::2]))
            assert any(i == j == v == w for (i,j),(v,w) in zip(pairs, pairs[1:]))
            cases += 1
    print(cases, "interval patterns at the long-word threshold")


def check_slack():
    num = 0
    for n in range(2, 6):
        for parts in product((0, 1, 2, 3, 7, 11), repeat=5):
            clipped = [min(n+1, i) for i in parts]
            if sum(parts) > n:
                c = sum(clipped)-n-1
                assert c >= 0
                remainder = c + sum(i-j for i,j in zip(parts, clipped))
                assert (sum(parts)-n)**2-1 == remainder**2 + 2*remainder
            else:
                assert tuple(clipped) == parts
            num += 1
    print(num, "split integer charges")


def choi(t,z):
    return (sum((t[i]**2+t[i-1]**2)*z[i]**2 for i in range(3)) -
            2*sum(t[i]*z[i]*t[j]*z[j] for j in range(3) for i in range(j)))


def check_proxies():
    count = 0
    for i,j in product(range(7), repeat=2):
        if i == j:
            continue
        for u,x,a,b,c,d in product((F(-1,2), F(1,3)), repeat=6):
            errors = (a-x-i*u, b-x-j*u, c-a, d-b)
            proxy = (c-d)/(i-j)
            assert proxy-u == (errors[0]-errors[1]+errors[2]-errors[3])/(i-j)
            assert (proxy-u)**2 <= 4*sum(err**2 for err in errors)
            count += 1
    assert 12000 >= 4*12*(1+3*9*8)
    # The Gram block on t_i z_i is 2I-J and has smallest eigenvalue -1.
    for t,z in product(product(range(-1,2), repeat=3), repeat=2):
        gram = (2*sum((a*b)**2 for a,b in zip(t,z)) -
                sum(a*b for a,b in zip(t,z))**2 +
                sum((t[i-1]*z[i])**2 for i in range(3)))
        assert 0 <= choi(t,z) == gram
    print(count, "two-proxy identities and 729 Choi evaluations")


def check_hard_plane():
    n = 0
    for length in range(2, 8):
        for word in strings(length):
            # All occurrences of the same name carry the same vector.
            base = [F(i-1, 5) for i in range(3)]
            u = [F(i+1, 40) for i in range(3)]
            z = [F(1-i, 8) for i in range(3)]
            values = [[x+r*y for x,y in zip(base,u)] for r in word]
            diff = [x-y for x,y in zip(values[1],values[0])]
            assert all(abs(c) < 1 for w in values for c in w)
            assert all(x-y-r*t == 0 for row,r in zip(values,word)
                       for x,y,t in zip(row,base,diff))
            assert diff == u and word[-1] != word[-2]
            assert choi(diff,z) == choi(u,z)
            n += 1
    print(n, "hard restrictions with shared reader values")


if __name__ == '__main__':
    check_codes_and_collisions()
    check_cuts()
    check_slack()
    check_proxies()
    check_hard_plane()
