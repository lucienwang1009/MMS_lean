"""Verify the Bernstein bounds for all lower-range probability inequalities."""
import argparse
import json
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import sys

import numpy as np
from fixed_slices import draws, power_controls, need

BASE = Path(__file__).resolve().parent.parent/'proof'
SCALE = 1<<29
LIMB = 1<<15


def upward(a,b):
    return -((-a)//b)


def integer_matrix(d,l,r):
    vals=power_controls(d,l,r)
    den=lcm(*(z.denominator for row in vals for z in row))
    return np.array([[int(v*den) for v in row] for row in vals],dtype=object)


def rounded(numer,den):
    return (2*numer+den)//(2*den)


def row_sum_max(a):
    return int(np.abs(a.astype(object)).sum(axis=1).max())


def max_abs(a):
    return int(np.abs(a.astype(object)).max())


def control_margin(raw,groups,row):
    for axis,key in enumerate(('p','u','mark')):
        if raw.shape[axis]>1:
            mat=integer_matrix(raw.shape[axis]-1,*map(F,row[key]))
            raw=np.moveaxis(np.tensordot(mat,raw,axes=(1,axis)),0,axis)
    table=raw.reshape(-1,raw.shape[-1])
    denominator=table[:,-1:]
    need(denominator.min()>0,'Bernstein denominator')
    beta,beta_den=draws(12,tuple(groups),*map(F,row['bg']),1)
    normal=np.array([max(1,upward(max_abs(r),beta_den)) for r in beta],dtype=object)
    arr=rounded(table[:,:-1]*(normal*SCALE),denominator)
    z=rounded(beta*SCALE,(normal*beta_den)[:,None])
    need(max_abs(arr)<2**61 and max_abs(z)<=SCALE,'quantization bounds')
    # All subsequent int64 reductions have a bound established with unbounded Python integers.
    arr=arr.astype(np.int64)
    z=z.astype(np.int64)
    ah,al=np.divmod(arr,LIMB)
    zh,zl=np.divmod(z,LIMB)
    hbound, lbound=row_sum_max(ah),row_sum_max(al)
    hh=hbound*max_abs(zh)
    cross=hbound*max_abs(zl)+lbound*max_abs(zh)
    ll=lbound*max_abs(zl)
    width=2*row_sum_max(arr)+2*len(groups)*SCALE+len(groups)
    need(max(hh,cross,ll,width,hh+upward(cross,LIMB)+upward(ll,LIMB**2)+width)<2**62,
         'integer matrix product bound')
    # Signed floor division preserves the lower bound, including negative entries.
    uncertainty=upward(width,4*LIMB**2)
    minimum=None
    for i in range(0,len(ah),256):
        h,l=ah[i:i+256],al[i:i+256]
        control=h@zh+(h@zl+l@zh)//LIMB+(l@zl)//LIMB**2
        value=int(control.min())-uncertainty
        minimum=value if minimum is None else min(minimum,value)
    need(minimum>=0,'negative lower bound')
    return minimum*10**6//((SCALE//LIMB)**2)


def run(base=BASE,names=()):
    sys.path.insert(0,str(base))
    import verify_new as original
    if not names:
        from kernel_identity import verify as verify_symbolic_identity
        verify_symbolic_identity()
    rows=json.loads((base/'certificates'/'cells.json').read_text())
    values={}
    for row in rows:
        if not names or row['name'] in names:
            values[row['name']]=control_margin(original.convert(row),original.GROUP,row)
            print(row['name'],values[row['name']],'certified ppm',flush=True)
    need(len(values)==(len(set(names)) if names else 16),'missing lower row')
    print('PASS',len(values),'continuous moment rows, minimum',min(values.values()),'ppm',flush=True)
    return values


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('names',nargs='*')
    parser.add_argument('--proof-dir',type=Path,default=BASE)
    args=parser.parse_args()
    run(args.proof_dir,args.names)
