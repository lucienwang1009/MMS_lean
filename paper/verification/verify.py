"""Check the polynomial inputs and the coordinate covers used in the article."""
import argparse
import json
import subprocess
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
AUDIT = ROOT / 'audit'
SLICES = ROOT / 'slices'
UPPER = ROOT / 'upper'
sys.path.insert(0, str(AUDIT))
sys.path.insert(0, str(ROOT / 'common'))

# Rectangle endpoints are in thousandths.
# These rectangles are included in the coordinate cover. The text proves them
# by induction, the boundary coupling and scalar moment inequalities.
ANALYTIC_LOWER = [(1000,1250,1475,1840),
                  (1250,1500,1300,1840), (0,1250,1500,1840)]
FIXED = [(33,8),(35,8),(37,8),(37,9),(38,9),(40,9),(41,10),(43,10)]


def read(path):
    return json.loads(path.read_text())


def box(a,b,c,d):
    return tuple(F(x,1000) for x in (a,b,c,d))


def covered(rectangles, right, top):
    xs = sorted({F(0),right} | {x for rect in rectangles for x in rect[:2] if 0<x<right})
    ys = sorted({F(0),top} | {y for rect in rectangles for y in rect[2:] if 0<y<top})
    for (a,b),(c,d) in product(zip(xs,xs[1:]),zip(ys,ys[1:])):
        assert any(l<=a and b<=r and u<=c and d<=v for l,r,u,v in rectangles), (a,b,c,d)


def domain(heads, background, t):
    """Original extrema covered by a certified interval for recentered entries."""
    l,r = map(F,background)
    if not heads:
        assert l <= 0 <= r
        return (0,r,0,-l)
    a,b = map(F,heads[0])
    assert len(heads)==1
    if a>=0:
        assert r>=b/(1-t)
        return (a,b,0,-l)
    assert b<=0 and l<=a/(1-t)
    return (0,r,-b,-a)


def lower():
    from lower_controls import run
    rows=read(ROOT/'proof/certificates/cells.json')
    rectangles=[box(*bounds) for bounds in ANALYTIC_LOWER]
    rectangles.append(box(1500,1600,1200,1840))  # Marked-extremes proposition.
    for row in rows:
        assert tuple(map(F,row['p']))==(F(2,9),F(1,4))
        assert tuple(map(F,row['u']))==(0,F(1,11))
        heads=[row['mark']] if row['mark'] else []
        rectangles.append(domain(heads,row['bg'],F(1,44)))
    covered(rectangles,F(8,5),F(46,25))
    run()


def middle():
    sys.path.insert(0,str(SLICES))
    import verify_twelfth
    import middle_one_marks
    from verify_eighth_moment import check_sampling_identities, verify_band
    check_sampling_identities()
    coeff=[-2000,44486522,40730554,-4736295,-9770601,-382010,633695,77509,-23668]
    cap=F(153,100)
    assert F(4,15)*(1-F(4,15))*cap**2 >= F(9,20)
    boxes=[(F(4,15),F(2,7)),(0,F(1,9)),(-cap,cap),(-cap,cap)]
    print('Middle complement, degree eight:',verify_band(coeff,F(61,100),boxes),'nodes',flush=True)
    verify_twelfth.verify()
    verify_twelfth.verify_auxiliary()
    rows=read(SLICES/'one_mark.json')
    rectangles=[box(0,1250,1500,1900),box(0,950,0,1100),box(1500,1600,1100,1890),box(1100,1600,1550,1890)]
    for row in rows:
        assert (F(row['pl']),F(row['ph']))==(F(4,19),F(2,9))
        rectangles.append(domain([[row['lo'],row['hi']]], [row['zlo'],row['zhi']],F(2,81)))
    covered(rectangles,F(8,5),F(189,100))
    middle_one_marks.verify(rows)
    print('PASS complete middle coordinate cover',flush=True)


def upper():
    sys.path.insert(0,str(UPPER))
    import sympy as sp
    import verify_conditioned as cond
    from coefficients48 import conditioned,conditioned475
    x=sp.symbols('x')
    for lo,hi,rows,end in [(F(1,5),F(5,24),conditioned,170),(F(5,24),F(4,19),conditioned475,171)]:
        cuts=[(0,65,155),(65,95,155),(95,125,155),(125,150,155),(150,end,110)]
        assert len(rows)==len(cuts)
        rectangles=[box(0,1250,1550,1890),box(1100,1600,1550,1890),box(1500,1600,1100,1890)]
        for pair,(left,right,cap) in zip(rows,cuts):
            for row in pair:
                g=sp.Poly(sum(v*x**j for j,v in enumerate(row)),x)
                assert row[0]<0 and g.count_roots(-sp.oo,0)==0 and (g-sp.Poly(cond.SCALE,x)).count_roots(0,sp.oo)==0
            tensor=cond.kernel(pair)
            cond.check_against_enumeration(tensor,pair)
            interval=(-F(cap,100),F(right,100)/(1-hi/8))
            for axis,(a,b) in enumerate([(lo,hi),(F(0),F(1,8)),(F(left,100),F(right,100)),interval,interval]):
                tensor=cond.transform(cond.bernstein_matrix(tensor.shape[axis]-1,a,b),tensor,axis)
            print('Upper one-mark',lo,hi,left,right,cap,cond.certify(tensor),'nodes',flush=True)
            rectangles.append(domain([[(F(left,100)),F(right,100)]], interval,hi/8))
        covered(rectangles,F(8,5),F(189,100))
    print('PASS ten intervals and both upper coordinate covers',flush=True)


def fixed():
    from fixed_slices import verify
    data=read(SLICES/'finite.json'); count=controls=0
    for (n,k),cut in zip(FIXED,(900,1120,950,900,1240,1100,900,1200)):
        rows=[r for r in data if (r['n'],r['k'])==(n,k)]
        assert rows
        rectangles=[box(0,1250,1300,1900)]  # M at or above cut is proved by the complement bound.
        if (n,k)==(37,8):
            rectangles.append(box(0,500,0,1100))
        p=F(k,n)
        assert F(19,10)**2*p*(2-3*p)>=1
        for row in rows:
            assert F(row['target'])>=p
            rectangles.append(domain(row['heads'],row['bg'],F(1,n)))
        covered(rectangles,F(cut,1000),F(19,10))
        for row in rows:
            margin,size=verify(row)
            print('Fixed',n,k,'population size',row['n'],'ppm',margin,'controls',size,flush=True)
            count+=1;controls+=size
    assert count==len(data)==25 and controls==301301
    print('PASS',len(FIXED),'fixed sizes,',count,'rows,',controls,'controls',flush=True)


if __name__=='__main__':
    if not __debug__:raise SystemExit('Keep Python assertions enabled.')
    parser=argparse.ArgumentParser(description=__doc__)
    modes={'lower':lower,'middle':middle,'upper':upper,'fixed':fixed}
    parser.add_argument('--part',choices=('all',*modes),default='all')
    args=parser.parse_args()
    if args.part=='all':
        for part in modes:
            subprocess.run([sys.executable,__file__,'--part',part],check=True)
        print('PASS all four verification groups',flush=True)
    else:
        modes[args.part]()
