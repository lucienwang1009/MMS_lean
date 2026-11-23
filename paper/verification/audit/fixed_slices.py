"""Exact finite-population certificate checker for the fixed-size rows."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, lcm, prod
from pathlib import Path
import json
import sys

import numpy as np
import sympy as sp


def need(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def partitions(n, first=2):
    if n == 0:
        yield ()
    for part in range(first, n+1):
        for tail in partitions(n-part, part):
            yield (part,) + tail


@lru_cache(None)
def log_coefficient(r, j):
    # (j-1)! S(r,j) from the inclusion-exclusion formula for surjections.
    return (-1)**(j-1) * (sum((-1)**(j-i)*comb(j,i)*i**r for i in range(j+1)) // j)


@lru_cache(None)
def weight(shape):
    coeffs = Counter({0:1})
    for r in shape:
        nxt = Counter()
        for h in range(1,r+1):
            for v,w in coeffs.items():
                nxt[v+h] += w*log_coefficient(r,h)
        coeffs = nxt
    count = factorial(sum(shape)) // (prod(factorial(j) for j in shape)
                                      * prod(factorial(j) for j in Counter(shape).values()))
    return tuple((r, count*v) for r,v in coeffs.items())


@lru_cache(None)
def shape_data(degree, m, s):
    shapes = [lam for j in range(degree+1) for lam in partitions(j)]
    groups = sorted({tuple(v-2 for v in sh if v>2) for sh in shapes},key=lambda g:(len(g),g))
    table = []
    for sh in shapes:
        scalar = sum(F(comb(s,j),comb(m,j))*w for j,w in weight(sh) if j<=s)
        group = groups.index(tuple(v-2 for v in sh if v>2))
        table.append((sum(sh),len(sh),scalar,group))
    return table, tuple(groups)


@lru_cache(None)
def power_controls(d,a,b):
    # Coefficients of the elementary symmetric polynomial on a multiset of
    # i copies of b and d-i copies of a. No subtraction of near-equal powers.
    return [[sum(F(comb(i,h)*comb(d-i,r-h),comb(d,r))*b**h*a**(r-h)
                 for h in range(r+1)) for r in range(d+1)] for i in range(d+1)]


@lru_cache(None)
def draws(degree, groups, lo, hi, splits):
    d = degree-2
    q = degree//3
    beta = sum((power_controls(d, lo+(hi-lo)*i/splits, lo+(hi-lo)*(i+1)/splits)
                for i in range(splits)), [])
    den = lcm(*(entry.denominator for row in beta for entry in row))
    z = np.array([[int(x*den) for x in row] for row in beta], dtype=object)
    ids = np.array(list(combinations_with_replacement(range(len(z)), q)))
    columns = []
    for g in groups:
        orders = set(permutations(g+(0,)*(q-len(g))))
        accum = np.zeros(len(ids),dtype=object)
        for order in orders:
            accum += prod(z[ids[:,i],r] for i,r in enumerate(order))
        columns.append(accum*(factorial(q)//len(orders)))
    return np.array(columns,dtype=object), factorial(q)*den**q


@lru_cache(None)
def interpolation(d):
    # Matrix of Bernstein functions at i/d, inverted over the rationals.
    m = sp.Matrix([[sp.Rational(comb(d,r)*i**r*(d-i)**(d-r),d**d) for r in range(d+1)]
                   for i in range(d+1)]).inv()
    den = lcm(*(int(v.q) for v in m))
    return np.array([[int(v*den) for v in r] for r in m.tolist()],dtype=object), den


@lru_cache(None)
def minorant(pol,scale):
    x = sp.Symbol('x')
    g = sp.Poly.from_list(pol[::-1],x)
    need(pol[0]<0 and g.count_roots(-sp.oo,0)==0
         and (g-sp.Poly(scale,x)).count_roots(0,sp.oo)==0, 'failed global sign')


def verify(row):
    n,k,d = (row[q] for q in ('n','k','deg'))
    heads = [tuple(map(F,h)) for h in row['heads']]
    marks=len(heads); m=n-marks
    scale=row.get('scale',10**12)
    masks=list(product((0,1),repeat=marks))
    need(len(row['polys'])==len(masks), 'branch count')
    for g in row['polys']:
        need(len(g)==d+1 and all(isinstance(v,int) for v in g),'polynomial coefficients')
        minorant(tuple(g),scale)
    group = shape_data(d,m,k)[1]
    nodes=[[l+(h-l)*i/d for i in range(d+1)] for l,h in heads]
    Q=F(n*(n-1),k*(n-k))
    target=F(row['target'])
    vals=[]
    for zs in product(*nodes):
        H=Q-sum(z*z for z in zs)-F(1,m)*sum(zs)**2
        v=[F(0)]*len(group)
        v[group.index(())]=-target*scale
        for pattern,pol in zip(masks,row['polys']):
            s=k-sum(pattern)
            a=sum(x*bit for x,bit in zip(zs,pattern))-F(s,m)*sum(zs)
            w=F(comb(m,s),comb(n,k))
            shifted=[sum(pol[r]*comb(r,t)*a**(r-t) for r in range(t,d+1))
                     for t in range(d+1)]
            for j,h,c,gi in shape_data(d,m,s)[0]:
                v[gi] += w*shifted[j]*H**h*c
        vals.append(v)
    denom=lcm(*(z.denominator for v in vals for z in v))
    table=np.array([[int(z*denom) for z in row] for row in vals],dtype=object)
    table=table.reshape((d+1,)*marks+(len(group),))
    if marks:
        matrix,invden=interpolation(d)
        for axis in range(marks):
            table=np.moveaxis(np.tensordot(matrix,table,axes=(1,axis)),0,axis)
        denom*=invden**marks
    basis,drawden=draws(d,group,*map(F,row['bg']),row.get('draw_splits',1))
    controls=table.reshape(-1,len(group)) @ basis
    bound=F(int(controls.min()),denom*drawden*scale)
    need(bound>=0,'negative coefficient in '+row.get('name',str((n,k))))
    return int(bound*10**6), controls.size


if __name__ == '__main__':
    values=json.loads(Path(sys.argv[1]).read_text())
    count=0
    for row in values:
        low,coeffs=verify(row)
        count+=coeffs
        print(row['n'],row['k'],row.get('name','-'),low,coeffs,flush=True)
    print('PASS',len(values),'rows',count,'Bernstein controls',flush=True)
