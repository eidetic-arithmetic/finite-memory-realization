"""Exact certificates for the next low-dimensional receiver theorems.

Requires the accompanying verify_low_dimension.py from the first receiver
certificate package.  No third-party Python packages are used.
"""
from fractions import Fraction as Q
from itertools import product
import json

from verify_low_dimension import (
    matrix, eye, rowmul, matmul, colmul, Span, probability_row,
    likelihood_basis, likelihood_quotient, common_left_receiver,
    certify_receiver,
)


def rank(a):
    s = Span()
    for row in a:
        s.add(row)
    return len(s)


def difference(a, b):
    return [[x-y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def zero(a):
    return all(x == 0 for row in a for x in row)


def rectangle_vertices(theta):
    choices = list(product(range(2), repeat=2))
    return choices, [
        [[theta[j] if choice[j] == i else Q(0) for j in range(2)]
         for i in range(2)] for choice in choices]


def rectangle_weights(y, theta, choices):
    weights = [(y[c[0]][0]/theta[0])*(y[c[1]][1]/theta[1]) for c in choices]
    assert probability_row(weights)
    return weights


def controlled_example():
    # Both native matrices are singular of rank two; their likelihood span
    # is all of Q^3, and they do not commute.  A->B is a rank-one collapse,
    # while B->A is invertible in the two-coordinate core.
    native = {
        'A': matrix([[Q(1,4), Q(1,8), Q(1,8)],
                     [Q(1,4), Q(3,8), Q(3,8)], [0,0,0]]),
        'B': matrix([[0,0,0], [Q(1,8), Q(1,4), Q(1,8)],
                     [Q(3,8), Q(1,4), Q(3,8)]]),
    }
    prior = [Q(1,3)]*3
    left = {
        'A': matrix([[Q(1,4), Q(1,4)], [Q(1,4), Q(3,4)], [0,0]]),
        'B': matrix([[0,0], [Q(1,4), Q(1,4)], [Q(3,4), Q(1,4)]]),
    }
    right = {
        'A': matrix([[1,0,0], [0,Q(1,2),Q(1,2)]]),
        'B': matrix([[Q(1,2),0,Q(1,2)], [0,1,0]]),
    }
    assert all(rank(a) == 2 for a in native.values())
    assert len(likelihood_basis(native)) == 3
    assert not zero(difference(matmul(native['A'],native['B']),
                               matmul(native['B'],native['A'])))
    theta, lift = {}, {}
    for a in native:
        assert matmul(left[a],right[a]) == native[a]
        assert all(probability_row(row) for row in right[a])
        masses = rowmul(prior,left[a])
        theta[a] = [x/sum(masses) for x in masses]
        assert rowmul(theta[a],right[a]) == prior
        lift[a] = [[prior[i]*left[a][i][j]/masses[j] for i in range(3)]
                   for j in range(2)]
        assert all(probability_row(row) for row in lift[a])
    core = {(a,b): matmul(right[a],left[b]) for a in native for b in native}
    assert rank(core['A','B']) == 1
    assert rank(core['B','A']) == 2
    choices, vertices = {}, {}
    for a in native:
        choices[a],vertices[a] = rectangle_vertices(theta[a])

    states = [('empty',)]
    for first in native:
        for tag in native:
            states += [('rectangle',first,tag,j) for j in range(4)]
        states += [('latched',first,j) for j in range(2)]
    index = {s:i for i,s in enumerate(states)}
    size = len(states)
    assert size == 21
    initial = [Q(s == ('empty',)) for s in states]
    readout = []
    for s in states:
        if s[0] == 'empty':
            readout.append(prior)
        elif s[0] == 'latched':
            readout.append(lift[s[1]][s[2]])
        else:
            _,first,tag,j = s
            latent = [sum(row) for row in vertices[tag][j]]
            readout.append(rowmul(latent,lift[first]))
    transitions = {}
    for letter in native:
        rows = []
        for s in states:
            row = [Q(0)]*size
            if s[0] == 'empty':
                j = choices[letter].index((0,1))
                row[index['rectangle',letter,letter,j]] = 1
            elif s[0] == 'latched':
                row[index[s]] = 1
            else:
                _,first,tag,j = s
                k = core[tag,letter]
                scale = sum(rowmul(theta[tag],k))
                y = [[x/scale for x in r] for r in matmul(vertices[tag][j],k)]
                if rank(k) == 1:
                    posterior = [sum(r) for r in y]
                    assert probability_row(posterior)
                    for latent,p in enumerate(posterior):
                        row[index['latched',first,latent]] = p
                else:
                    assert rowmul(theta[tag],k) == [scale*x for x in theta[letter]]
                    weights = rectangle_weights(y,theta[letter],choices[letter])
                    for j2,p in enumerate(weights):
                        row[index['rectangle',first,letter,j2]] = p
                    reconstructed = [[sum(weights[j2]*vertices[letter][j2][i][j3]
                                          for j2 in range(4))
                                      for j3 in range(2)] for i in range(2)]
                    assert reconstructed == y
            assert probability_row(row)
            rows.append(row)
        transitions[letter] = rows
    all_words = certify_receiver(native,prior,initial,transitions,readout)
    return {
        'native': native, 'prior': prior,
        'native_ranks': {a:rank(m) for a,m in native.items()},
        'native_commutator_nonzero': True,
        'likelihood_dimension': 3,
        'L': left, 'R': right, 'theta': theta,
        'core': {a+b:k for (a,b),k in core.items()},
        'core_ranks': {a+b:rank(k) for (a,b),k in core.items()},
        'states': states, 'initial': initial,
        'transitions': transitions, 'readout': readout,
        'all_word_certificate': all_words,
    }


def observable_commutation_example():
    # The native matrices do not commute, but they act as B and B^2 on the
    # two-dimensional likelihood space.  Their discarded direction changes.
    b = matrix([[Q(1,2),Q(1,4)], [Q(1,8),Q(3,8)]])
    k = matrix([[1,0],[Q(1,2),Q(1,2)],[0,1]])
    embed = matrix([[1,0,0],[0,0,1]])
    def native_matrix(core, eps):
        base = matmul(matmul(k,core),embed)
        return [[x-e*y for x,y in zip(row,[1,-2,1])]
                for row,e in zip(base,eps)]
    native = {
        'A': native_matrix(b,[Q(1,32),Q(1,16),Q(1,32)]),
        'B': native_matrix(matmul(b,b),[Q(1,64),Q(1,128),Q(1,256)]),
    }
    prior = [Q(1,3)]*3
    v = likelihood_basis(native)
    assert len(v) == 2
    commutator = difference(matmul(native['A'],native['B']),
                           matmul(native['B'],native['A']))
    assert not zero(commutator)
    assert all(colmul(commutator,col) == [0,0,0] for col in v)
    quotient = likelihood_quotient(native,prior)
    alpha,t,c = common_left_receiver(quotient['matrices'],quotient['prior'])
    lifted = matmul(c,quotient['lift'])
    all_words = certify_receiver(native,prior,alpha,t,lifted)
    return {'native':native,'commutator':commutator,'likelihood_basis':v,
            'commutator_annihilates_likelihood_space':True,
            'quotient':quotient,'all_word_certificate':all_words}


def infinite_plane_orbit_but_trivial_posterior():
    # This prevents interpreting an infinite plane orbit as a hardness or
    # nonrealizability certificate.  Both matrices are stochastic, so f=prior.
    a = matrix([[Q(1,2),Q(1,2),0], [0,Q(1,3),Q(2,3)], [0,0,1]])
    s = matrix([[1,0,0], [0,Q(1,2),Q(1,2)],
                [Q(1,2),Q(1,4),Q(1,4)]])
    a_inverse = matrix([[2,-3,2], [0,3,-2], [0,0,1]])
    assert matmul(a,a_inverse) == eye(3)
    assert rank(a) == 3 and rank(s) == 2
    assert all(probability_row(row) for m in (a,s) for row in m)
    # Exact induction certificate for the annihilator of row(S A^n).
    # n_n=(7*2^n-6*3^n-1, 2*3^n-1, -1).
    for coefficient,eigenvalue in [([7,0,0],2),([-6,2,0],3),([-1,-1,-1],1)]:
        c = [Q(x) for x in coefficient]
        assert colmul(a_inverse,c) == [eigenvalue*x for x in c]
    n0 = [Q(0),Q(1),Q(-1)]
    assert colmul(s,n0) == [0,0,0]
    assert [7-6-1,2-1,-1] == n0
    native = {'A':a,'S':s}
    prior = [Q(1,3)]*3
    certificate = certify_receiver(native,prior,[Q(1)],
                                   {a:[[Q(1)]] for a in native},[prior])
    return {'native':native,'annihilator_formula':
            '(7*2^n-6*3^n-1, 2*3^n-1, -1)',
            'infinite_orbit_reason':'last coordinate is -1; second is strictly increasing',
            'all_word_certificate':certificate}


if __name__ == '__main__':
    result = {
        'arithmetic':'exact rational fractions; all-word reachable-span certificates',
        'controlled_rank_two':controlled_example(),
        'observational_commutation':observable_commutation_example(),
        'infinite_plane_orbit_is_not_hardness':infinite_plane_orbit_but_trivial_posterior(),
    }
    print(json.dumps(result,default=str,indent=2))
