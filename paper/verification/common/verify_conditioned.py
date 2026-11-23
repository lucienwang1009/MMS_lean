"""Conditioned eighth-moment bound. All domain and coefficient checks are exact."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import numpy as np

from verify_eighth_moment import partitions, shape_weights, bernstein_matrix, transform, require

SCALE = 10**10


@lru_cache(None)
def factor_product(factors):
    # Coefficients of the univariate product of (1 - j*x).
    result = np.array([1], dtype=object)
    for j in factors:
        if j:
            result = np.convolve(result, np.array([1,-j],dtype=object))
    return result


@lru_cache(None)
def cleared_factor(status, distinct, count, shift_power, energy_power):
    j,s,t,r,l = status, distinct, count, shift_power, energy_power
    p_power = s+4-t+l+(r if j==0 else 0)+j
    q_power = 4-t+l+(r if j==1 else 0)+1-j
    joint = factor_product((1,)*(8-r+t-2*l) + tuple(range(s+1,9)))
    u_only = factor_product(tuple(range(j,j+s)))
    p_only = factor_product((1,)*q_power)
    coeff = np.zeros((34,26), dtype=object)
    for d, v in enumerate(joint):
        coeff[p_power+d:p_power+d+len(p_only), d:d+len(u_only)] += v*p_only[:,None]*u_only[None,:]
    return coeff


@lru_cache(None)
def moment_terms(order):
    terms = []
    for shape in partitions(order):
        a,b = ([part-2 for part in shape if part>2]+[0,0])[:2]
        for distinct,weight in shape_weights(shape).items():
            terms.append((len(shape),distinct,weight,a,b))
    return terms


def kernel(pair):
    coeff = np.zeros((34,26,9,7,7), dtype=object) # p, 1/k, M, first draw, second draw
    for j, poly in enumerate(pair):
        numerator = list(poly)
        if j == 1:
            numerator[0] -= SCALE  # weighted by p on this branch
        for degree, coefficient in enumerate(numerator):
            for m in range(degree+1):
                r = degree-m
                for t,s,weight,a,b in moment_terms(m):
                    for l in range(t+1):
                        signed = coefficient*comb(degree,m)*weight*comb(t,l)*(-1)**(l+(r if j==0 else 0))
                        term = signed*cleared_factor(j,s,t,r,l)
                        coeff[:,:,r+2*l,a,b] += term
                        coeff[:,:,r+2*l,b,a] += term
    slices = []
    for i in range(5):
        used = np.nonzero(coeff.any(axis=tuple(j for j in range(5) if j!=i)))[0]
        slices.append(slice(0,int(used[-1])+1))
    return coeff[tuple(slices)]


def check_against_enumeration(tensor, pair):
    # These 16 rational entries give a centered four-sum of variance exactly one.
    # This check tests the cleared polynomial against its probability interpretation.
    from itertools import combinations
    values = [F(3,2), F(-3,2), F(1,2), F(-1,2)] + [F(0)]*12
    n, k = 16, 4
    p, u, M = F(k,n), F(1,k), values[0]
    v = p*u
    residual = [x + M*v/(1-v) for x in values[1:]]
    energy = sum(x*x for x in residual)
    raw = [sum(x**(i+2) for x in residual)/energy for i in range(7)]
    total = 0
    for sample in combinations(range(n), k):
        poly = pair[int(0 in sample)]
        value = sum(values[i] for i in sample)
        total += sum(c*value**power for power,c in enumerate(poly))
    expected = total/comb(n,k) - SCALE*p
    denom = 2*(p*(1-p))**4*(1-v)**8
    for i in range(1,9):
        denom *= (1-i*v)
    # Contract the three scalar powers first; this is quicker than converting
    # the entire multivariate coefficient array into fractions at once.
    reduced = tensor
    for value in [p,u,M]:
        denom_base = value.denominator
        deg = reduced.shape[0]-1
        weights = np.array([value.numerator**i*denom_base**(deg-i) for i in range(deg+1)],dtype=object)
        reduced = np.tensordot(weights,reduced,axes=(0,0))
        denom *= denom_base**deg
    actual = sum(reduced[a,b]*raw[a]*raw[b] for a,b in np.ndindex(reduced.shape))
    require(actual == denom*expected, "Direct sample enumeration disagrees with the conditioned kernel")


def certify(tensor, depth=0):
    if tensor.min() >= 0:
        return 1
    require(depth < 36, "Uncertified conditioned rectangle")
    axis = (3,4,0,2,1)[depth%5]
    degree = tensor.shape[axis]-1
    left = np.array([[comb(i,j)*2**(degree-i) if j<=i else 0 for j in range(degree+1)]
                     for i in range(degree+1)],dtype=object)
    return 1+certify(transform(left,tensor,axis),depth+1)+certify(transform(left[::-1,::-1],tensor,axis),depth+1)
