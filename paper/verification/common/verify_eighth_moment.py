"""Exact minorant and Bernstein verification for the bounded-entry branch.

Dependencies: Python 3.10+, SymPy and NumPy. The NumPy arrays contain Python
integers; the polynomial transformations use only exact arithmetic.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, lcm, prod

import numpy as np
import sympy as sp

SCALE = 10**8
p_symbol, u_symbol = sp.symbols("p u")
p, u, one = (sp.Poly(expr, p_symbol, u_symbol) for expr in (p_symbol, u_symbol, 1))


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check_minorant(coefficients):
    x = sp.symbols("x")
    poly = sp.Poly(sum(a * x**i for i, a in enumerate(coefficients)), x)
    require(poly.eval(0) < 0, "Incorrect intercept")
    require(poly.count_roots(-sp.oo, 0) == 0, "Negative-half-line root")
    require((poly - sp.Poly(SCALE, x)).count_roots(0, sp.oo) == 0, "Positive-half-line root")


@lru_cache(None)
def stirling(n, j):
    if n == j == 0:
        return 1
    if not 1 <= j <= n:
        return 0
    return stirling(n - 1, j - 1) + j * stirling(n - 1, j)


def partitions(n, smallest=2):
    if n == 0:
        yield ()
    for part in range(smallest, n + 1):
        for tail in partitions(n - part, part):
            yield (part,) + tail


def shape_weights(shape):
    """Map number of distinct sampled indices to its signed integer weight."""
    split_counts = Counter()
    denominator = prod(factorial(j) for j in shape) * prod(factorial(t) for t in Counter(shape).values())
    multiplicity = factorial(sum(shape)) // denominator
    for slots in product(*(range(1, j + 1) for j in shape)):
        weight = prod((-1)**(s - 1) * factorial(s - 1) * stirling(j, s) for j, s in zip(shape, slots))
        split_counts[sum(slots)] += weight * multiplicity
    return split_counts


def check_sampling_identities():
    # Compare the power-sum expansion with direct enumeration on a small population.
    entries = [-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5]
    k, n = 4, len(entries)
    sums = [sum(sample) for sample in combinations(entries, k)]
    powers = [sum(x**m for x in entries) for m in range(9)]
    for m in range(2, 9):
        from_shapes = 0
        for shape in partitions(m):
            weights = shape_weights(shape)
            coefficient = sum(w * Fraction(comb(k, j), comb(n, j)) for j, w in weights.items())
            from_shapes += coefficient * prod(powers[j] for j in shape)
        require(from_shapes == Fraction(sum(x**m for x in sums), len(sums)), f"Moment {m} disagrees")


def product_poly(polys):
    return prod(polys, start=one)


denominator = (p * (1 - p))**4 * product_poly(1 - j*p*u for j in range(1, 8))


@lru_cache(None)
def cleared_inclusion(number_of_parts, distinct):
    # denominator times pi_distinct / c**number_of_parts
    return ((p*(1-p))**(4-number_of_parts) * (1-p*u)**number_of_parts * p**distinct
            * product_poly(1-j*u for j in range(1, distinct))
            * product_poly(1-j*p*u for j in range(distinct, 8)))


def kernel_coefficients(coefficients_in, target):
    coefficients = defaultdict(int)

    def add(poly, a, b):
        for (i, j), coefficient in poly.terms():
            coefficients[i, j, a, b] += int(coefficient)

    add(2*(target.denominator*coefficients_in[0] - target.numerator*SCALE*p)*denominator, 0, 0)
    for m in range(2, 9):
        for shape in partitions(m):
            coeff = sum((weight * cleared_inclusion(len(shape), total)
                         for total, weight in shape_weights(shape).items()), start=0*one)
            exponents = [j-2 for j in shape if j>2] + [0, 0]
            a, b = exponents[:2]
            add(target.denominator*coefficients_in[m]*coeff, a, b)
            add(target.denominator*coefficients_in[m]*coeff, b, a)
    return coefficients


def bernstein_matrix(degree, left, right):
    # Rows convert power coefficients into Bernstein control coefficients on [left,right].
    mat = [[sum(Fraction(comb(j,t)*comb(i,t), comb(degree,t))
                * left**(j-t) * (right-left)**t for t in range(min(i,j)+1))
            for j in range(degree+1)] for i in range(degree+1)]
    common = lcm(*(value.denominator for row in mat for value in row))
    return np.array([[int(value*common) for value in row] for row in mat], dtype=object)


def transform(matrix, tensor, axis):
    return np.moveaxis(np.tensordot(matrix, tensor, axes=(1,axis)), 0, axis)


def certify_bernstein(tensor, depth=0):
    if tensor.min() >= 0:
        return 1
    require(depth < 31, "Uncertified rectangle")
    axis = (2,3,0,1)[depth % 4]
    degree = tensor.shape[axis]-1
    # Midpoint de Casteljau matrices, both scaled by the positive factor 2**degree.
    left = np.array([[comb(i,j)*2**(degree-i) if j<=i else 0
                      for j in range(degree+1)] for i in range(degree+1)], dtype=object)
    right = left[::-1,::-1]
    return 1 + certify_bernstein(transform(left,tensor,axis),depth+1) + certify_bernstein(transform(right,tensor,axis),depth+1)


def verify_band(minorant, target, domain):
    check_minorant(minorant)
    coefficients = kernel_coefficients(minorant, target)
    degrees = [max(indices[j] for indices, value in coefficients.items() if value) for j in range(4)]
    tensor = np.zeros(tuple(d+1 for d in degrees), dtype=object)
    for indices, value in coefficients.items():
        tensor[indices] = value
    for axis, (left, right) in enumerate(domain):
        tensor = transform(bernstein_matrix(degrees[axis],left,right),tensor,axis)
    return certify_bernstein(tensor)
