"""Exact moments and polynomial minorants for the lower range."""
from collections import Counter
from functools import lru_cache
from math import comb, factorial, prod
import numpy as np
import sympy as sp
D = 12
SCALE = 10 ** 18

def require(cond, msg):
    if not cond:
        raise ArithmeticError(msg)

def parts(n, lo=2):
    """Yield partitions with all parts at least two. The empty partition controls the constant term."""
    if not n:
        yield ()
    else:
        for j in range(lo, n + 1):
            for s in parts(n - j, j):
                yield ((j,) + s)
SH = [s for d in range(13) for s in parts(d)]
GROUP = sorted({tuple((j - 2 for j in s if j > 2)) for s in SH}, key=lambda s: (len(s), s))
ID = {g: i for i, g in enumerate(GROUP)}

@lru_cache(None)
def stir(n, i):
    if not n:
        return int(i == 0)
    return 0 if i < 1 or i > n else stir(n - 1, i - 1) + i * stir(n - 1, i)

@lru_cache(None)
def weights(s):
    """Expand the product of log generating-function coefficients for a partition. Each index counts distinct sampled labels."""
    row = [1]
    for m in s:
        row = np.convolve(np.array(row, dtype=object), np.array([0] + [(-1) ** (j - 1) * factorial(j - 1) * stir(m, j) for j in range(1, m + 1)], dtype=object))
    multi = factorial(sum(s)) // (prod((factorial(j) for j in s)) * prod((factorial(j) for j in Counter(s).values())))
    return [(j, int(x) * multi) for j, x in enumerate(row) if x]

@lru_cache(None)
def prodpoly(items):
    row = np.array([1], dtype=object)
    for x in items:
        if x:
            row = np.convolve(row, np.array([1, -x], dtype=object))
    return row

@lru_cache(None)
def inclusion(mark, bit, s):
    """Clear the falling-factorial denominator of a conditional inclusion probability, then sum with its shape weights. Axes are powers of p and u."""
    A = np.zeros((13, 13), dtype=object)
    for nr, weight in weights(s):
        diag = prodpoly(tuple(range(mark + nr, mark + D)))
        u = prodpoly(tuple(range(bit, bit + nr)))
        for j, v in enumerate(diag):
            A[nr + j, j:j + len(u)] += weight * v * u
    return A

def add_factor(mat, deg, axis):
    """Multiply a bivariate power polynomial by (1-p)^deg or (1-pu)^deg."""
    if deg == 0:
        return mat
    p, u = mat.shape
    inc = int(axis == 'diag') * deg
    A = np.zeros((p + deg, u + inc), dtype=object)
    for i in range(deg + 1):
        j = i if inc else 0
        A[i:i + p, j:j + u] += (-1) ** i * comb(deg, i) * mat
    return A

@lru_cache(None)
def templates(mark):
    """Build the exact power coefficients for each conditional raw moment after clearing the common denominator. Store only its nonzero entries."""
    out = []
    for b in range(mark + 1):
        for j in range(D + 1):
            tensor = np.zeros((39, 32, 13 if mark else 1, len(GROUP)), dtype=object)
            for sh in SH:
                m = sum(sh)
                t = len(sh)
                r = j - m
                if r < 0 or (r and (not mark)):
                    continue
                a = ID[tuple((i - 2 for i in sh if i > 2))]
                for L in range(t + 1 if mark else 1):
                    if mark:
                        pp = 6 - t + L + (r if b == 0 else 0) + b
                        qq = 6 - t + L + (r if b == 1 else 0) + 1 - b
                        diag = D - r + t - 2 * L
                        c = comb(j, m) * comb(t, L) * (-1) ** (L + (r if b == 0 else 0))
                        Z = r + 2 * L
                    else:
                        pp = qq = 6 - t
                        diag = t
                        c = 1
                        Z = 0
                    A = add_factor(add_factor(inclusion(mark, b, sh), qq, 'p'), diag, 'diag')
                    p, u = A.shape
                    tensor[pp:pp + p, :u, Z, a] += c * A
            ind = np.flatnonzero(tensor).astype(np.int32)
            out.append((ind, tensor.ravel()[ind].copy()))
    return out

def active(T):
    ids = [np.flatnonzero(T.any(axis=tuple((j for j in range(T.ndim) if j != i)))) for i in range(T.ndim - 1)]
    return T[tuple((slice(0, int(g[-1]) + 1) for g in ids))]

def make_raw(polys, mark):
    """Assemble numerator and denominator for the announced win-probability margin F-p. The selected branch has probability p."""
    out = np.zeros((39, 32, 13 if mark else 1, len(GROUP)), dtype=object)
    flat = out.ravel()
    U = templates(mark)
    co = [a for g in polys for a in g]
    if mark:
        co[13] -= SCALE
    for c, (ind, x) in zip(co, U):
        if c:
            flat[ind] += c * x
    den = np.zeros(out.shape[:-1], dtype=object)
    for b in range(mark + 1):
        ind, x = U[b * 13]
        require(all(ind % len(GROUP) == 0), 'constant group')
        den.ravel()[ind // len(GROUP)] += x
    if not mark:
        out[1:, :, :, 0] -= SCALE * den[:-1, :, :]
    return active(np.concatenate([out, (den * SCALE)[:, :, :, None]], axis=3))

@lru_cache(None)
def minorant(pol):
    x = sp.Symbol('x')
    g = sp.Poly.from_list(list(reversed(pol)), x)
    require(pol[0] < 0 and g.count_roots(-sp.oo, 0) == 0 and ((g - sp.Poly(SCALE, x)).count_roots(0, sp.oo) == 0), 'global minorant')

def convert(row):
    ps = row['polys']
    mark = int(row['mark'] is not None)
    require(len(ps) == mark + 1 and all((len(g) == 13 for g in ps)), 'polynomial count')
    for g in ps:
        minorant(tuple(g))
    return make_raw(ps, mark)
