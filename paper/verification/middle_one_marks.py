"""Rational one-mark bounds for both signs of the distinguished entry."""
from fractions import Fraction as F
import sympy as sp
from verify_eighth_moment import require
import verify_conditioned as C

def verify(rows):
    x=sp.symbols('x')
    for r in rows:
        pl,ph,lo,hi,cap,zl,zh=[F(r[k]) for k in ('pl','ph','lo','hi','other','zlo','zhi')]
        require((zl,zh)==((-cap,hi/(1-ph/9)) if lo>=0 else (lo/(1-ph/9),cap)), 'Residual coordinate interval')
        pair=r['polys']
        for row in pair:
            g=sp.Poly(sum(c*x**i for i,c in enumerate(row)),x)
            require(row[0]<0 and g.count_roots(-sp.oo,0)==0 and
                    (g-sp.Poly(C.SCALE,x)).count_roots(0,sp.oo)==0,'One-mark minorant')
        t=C.kernel(pair)
        C.check_against_enumeration(t,pair)
        for i,(a,b) in enumerate(((pl,ph),(F(0),F(1,9)),(lo,hi),(zl,zh),(zl,zh))):
            t=C.transform(C.bernstein_matrix(t.shape[i]-1,a,b),t,i)
        print('Mark',lo,hi,'opposite cap',cap, C.certify(t),'nodes.',flush=True)

