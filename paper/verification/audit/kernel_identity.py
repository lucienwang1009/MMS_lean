"""Check the full continuous moment kernels symbolically in p and t=1/n.

The supplied templates use p and u=1/k. Each term p^i u^j becomes p^(i-j) t^j.
The independent expansion works directly in p,t using the conditional law.
"""
from functools import lru_cache
from math import comb
from pathlib import Path
import sys
import numpy as np

from fixed_slices import partitions, weight, need

D=12
pow_shape=(39,32)


@lru_cache(None)
def linear_product(terms):
    poly=[1]
    for slope in terms:
        new=poly+[0]
        for j,v in enumerate(poly):
            new[j+1]-=slope*v
        poly=new
    return tuple(poly)


@lru_cache(None)
def inclusion(a,b,shape):
    # Clear the inclusion ratio with the same degree-12 common denominator.
    # Its numerator is homogeneous in (p,t) and the unused factors depend only on t.
    acc=np.zeros((13,13),dtype=object)
    for d,co in weight(shape):
        diagonal=linear_product(tuple(range(b,b+d)))
        tail=np.array(linear_product(tuple(range(a+d,a+D))),dtype=object)
        for v,mult in enumerate(diagonal):
            if mult:
                acc[d-v,v:v+len(tail)] += co*mult*tail
    return acc


@lru_cache(None)
def ppoly(a,b,h,j2,shift):
    # [p(1-p)]^(6-h+j2) times the mask probability and (b-p)^shift.
    e=6-h+j2
    coeff=list(linear_product((1,)*(e+int(bool(a) and b==0))))
    pref=e+int(bool(a) and b==1)
    if shift and b==0:
        pref+=shift
        if shift%2:coeff=[-x for x in coeff]
    elif shift:
        coeff=np.convolve(np.array(coeff,dtype=object),
                          np.array(linear_product((1,)*shift),dtype=object)).tolist()
    return (0,)*pref+tuple(coeff)


@lru_cache(None)
def product_base(a,b,shape,shift,j2):
    h=len(shape)
    pc=ppoly(a,b,h,j2,shift)
    tc=linear_product((1,)*(D-shift+h-2*j2 if a else h))
    inc=inclusion(a,b,shape)
    tmp=np.zeros((len(pc)+12,13),dtype=object)
    for j,s in enumerate(pc):
        if s:tmp[j:j+13,:]+=s*inc
    value=np.zeros((len(tmp),len(tc)+12),dtype=object)
    for j,s in enumerate(tc):
        if s:value[:,j:j+13]+=s*tmp
    # Strip the harmless padding introduced by representing all inclusion degrees at once.
    px=np.flatnonzero(value.any(axis=1)); tx=np.flatnonzero(value.any(axis=0))
    if not len(px):return np.zeros((1,1),dtype=object)
    return value[:px[-1]+1,:tx[-1]+1]


def verify():
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'proof'))
    import verify_new as original
    shapes=[s for j in range(D+1) for s in partitions(j)]
    groups=sorted({tuple(j-2 for j in s if j>2) for s in shapes},key=lambda g:(len(g),g))
    need(groups==original.GROUP,'group indexing')
    nonzero=0; templates=0
    for marks in (0,1):
        original_terms=original.templates(marks)
        for bit in range(marks+1):
            for order in range(D+1):
                cur=np.zeros(pow_shape+((13 if marks else 1),len(groups)),dtype=object)
                for sh in shapes:
                    degree=sum(sh)
                    r=order-degree
                    if r<0 or (r and not marks):continue
                    col=groups.index(tuple(j-2 for j in sh if j>2))
                    for j2 in range(len(sh)+1 if marks else 1):
                        zpower=r+2*j2
                        base=product_base(marks,bit,sh,r,j2)
                        coef=(-1)**j2*comb(len(sh),j2)*comb(order,degree)
                        x,y=base.shape
                        cur[:x,:y,zpower,col]+=coef*base
                ind,co=original_terms[13*bit+order]
                i,j,z,g=np.unravel_index(ind,cur.shape)
                need(np.all(i>=j),'negative p power after u=t/p')
                need(np.count_nonzero(cur)==len(co),'support size')
                need(np.array_equal(cur[i-j,j,z,g],co),'symbolic coefficient disagreement')
                nonzero+=len(co)
                templates+=1
    print('PASS',templates,'full moment templates,',nonzero,'nonzero coefficients; every other coefficient zero.',flush=True)


if __name__=='__main__':
    verify()
