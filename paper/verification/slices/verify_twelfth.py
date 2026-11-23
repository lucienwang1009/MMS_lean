"""Verify the twelfth-moment polynomial for small standardized coordinates."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import comb, lcm, prod
from pathlib import Path
import json
import numpy as np
import sympy as sp
from verify_eighth_moment import partitions, shape_weights, bernstein_matrix, transform, require

ORDER = 12
DRAWS = 4
SCALE = 10**12
SHAPES = [s for j in range(2,ORDER+1) for s in partitions(j)]
P, U = sp.symbols('p u')
p,u,one = (sp.Poly(x,P,U) for x in (P,U,1))

@lru_cache(None)
def factors(indices, var):
    x={'p':p,'u':u,'pu':p*u}[var]
    return prod((1-i*x for i in indices),start=one)

@lru_cache(None)
def sample_factor(t,d):
    return ((p*(1-p))**(6-t)*(1-p*u)**t*p**d
            *factors(tuple(range(1,d)),'u')*factors(tuple(range(d,12)),'pu'))

def coefficient_rows(poly, pl,ph, ul,uh, multiplier=F(1)):
    denom=(p*(1-p))**6*factors(tuple(range(1,12)),'pu')
    coeff=[(multiplier.denominator*poly[0]-multiplier.numerator*SCALE*p)*denom]
    for s in SHAPES:
        coeff.append(multiplier.denominator*poly[sum(s)]*sum((w*sample_factor(len(s),d)
                       for d,w in shape_weights(s).items()),start=0*one))
    dp=max(g.degree(P) for g in coeff); du=max(g.degree(U) for g in coeff)
    t=np.zeros((int(dp)+1,int(du)+1,len(coeff)),dtype=object)
    for j,g in enumerate(coeff):
        for (i,k),v in g.terms():t[i,k,j]=int(v)
    for axis,(lo,hi) in enumerate(((pl,ph),(ul,uh))):
        t=transform(bernstein_matrix(t.shape[axis]-1,lo,hi),t,axis)
    return t.reshape((-1,len(coeff)))

def four_draw_rows(zl,zh):
    degree=ORDER-2
    # Rows in this matrix give all the Bernstein coefficients for each scalar power.
    powers=bernstein_matrix(degree,zl,zh)
    den=powers[0,0]
    inds=np.array(list(combinations_with_replacement(range(degree+1),DRAWS)))
    out=[np.full(len(inds),24*den**DRAWS,dtype=object)]
    for s in SHAPES:
        exps=tuple(i-2 for i in s if i>2)
        perms=set(permutations(exps+(0,)*(DRAWS-len(exps))))
        out.append((24//len(perms))*sum(
            prod(powers[inds[:,j],i] for j,i in enumerate(perm)) for perm in perms))
    return np.array(out)

def verify():
    poly=json.loads(Path(__file__).with_name('small_coordinates.json').read_text())
    x=sp.Symbol('x'); g=sp.Poly(sum(a*x**i for i,a in enumerate(poly)),x)
    require(poly[0]<0 and g.count_roots(-sp.oo,0)==0 and
            (g-sp.Poly(SCALE,x)).count_roots(0,sp.oo)==0,'Minorant fails')
    a=coefficient_rows(poly,F(4,19),F(2,9),F(0),F(1,9))
    b=four_draw_rows(F(-11,10),F(19,20))
    values=a@b
    require(values.min()>=0,'A twelfth-moment coefficient is negative')
    print('Degree twelve:',values.size,'nonnegative Bernstein coefficients.',flush=True)

def verify_auxiliary():
    target=F(63,100);left=F(2,7);x=sp.Symbol('x')
    for row in json.loads(Path(__file__).with_name('auxiliary.json').read_text()):
        l,h,cap=map(F,[row['lo'],row['hi'],row['cap']]);co=row['coeff']
        require(l==left and h>l and cap*cap*l*(1-l)>=F(12,25),'Auxiliary domain')
        left=h;g=sp.Poly(sum(a*x**i for i,a in enumerate(co)),x)
        require(co[0]<0 and g.count_roots(-sp.oo,0)==0 and
                (g-sp.Poly(SCALE,x)).count_roots(0,sp.oo)==0,'Auxiliary minorant')
        a=coefficient_rows(co,l,h,F(0),F(1,9),target)
        values=a@four_draw_rows(-cap,cap)
        require(values.min()>=0,'Uncertified auxiliary coefficient')
        print('Complement degree twelve',l,h,cap,values.size,'coefficients.',flush=True)
    require(left==F(1,3) and F(75,119)>target,'Auxiliary coverage')

if __name__=='__main__':verify();verify_auxiliary()
