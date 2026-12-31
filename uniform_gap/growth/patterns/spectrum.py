"""Logarithmic spectrum of fixed outer differences. Standard library only.

Examples (physical spins, unordered)
    python spectrum.py 15.5 16 16 16
    python spectrum.py 15.5 16 16 17 --levels 16
    python spectrum.py --check
The values are coefficients of the iterated limit, not finite q.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations_with_replacement as quadruples, count
from math import log


def label(spins):
    x = sorted(spins)
    if len(x)!=4 or min(x)<=0 or any((2*s).denominator!=1 for s in x):
        raise ValueError("Supply four positive physical spins with integral doubles.")
    half = sum(x).denominator==2
    if half:
        i, = [i for i,s in enumerate(x) if sum((s-v)%1!=0 for v in x)==3]
        x.insert(0,x.pop(i))
    shifts = [sum(x)-2*(x[0]+s) for s in x[1:]]
    return half, shifts


def passes(r,half,s):
    """Test a single frequency against one of three pairings."""
    if not half:
        return r>abs(s) and (r-abs(s))%2==1
    k, i = s-F(1,2), r-F(1,2)
    return i<k or i>=abs(k) and (i-k)%2==0


def spectrum(half,shifts,levels):
    ans = []
    for i in count():
        r = F(i+1)-F(half,2)
        if len(ans)>=levels and r>=ans[levels-1]:
            return ans[:levels]
        offset = sum(passes(r,half,s) for s in shifts)%2
        ans += [r*(2*j+2-offset) for j in range(levels)]
        ans = sorted(ans)[:levels]


def harmonic(n):
    return sum((F(1,j) for j in range(1,n+1)), F(0))


def cost(shifts):
    ds = sorted(int(abs(s)-F(1,2)) for s in shifts)
    return ds,sum(harmonic(i) for i in ds)


def show(spins,levels):
    half, shifts = label(spins)
    print("Common spin", "half-odd" if half else "integral")
    print("Pair-sum differences" + (" (exceptional spin second)" if half else ""),
          *map(str,shifts))
    vals = spectrum(half,shifts,levels)
    print("Limits of L sigma_i / pi, with multiplicity")
    print(*map(str,vals))
    if half:
        ds,H = cost(shifts)
        print("Harmonic indices", *ds)
        print("Sum of harmonic numbers", H)
        print("Coefficient in (a*/sigma_1) = L - C + o(1)")
        print("C = 5 log(2) - 4 + EulerGamma +",H,
              "=", format(5*log(2)-4+0.5772156649015329+float(H),".12f"))
    print("First take the matrix limit at fixed c, then L = log(1/c^2) -> infinity.")


def check():
    """Compare the three-split rule to the explicit two-list construction."""
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rows = sets = 0
    wins = {}
    for b,c,d in quadruples(range(17),3):
        spins = [F(v+1,2) for v in (0,b,c,d)]
        half,shifts = label(spins)
        x,y,z,w = spins
        r0 = F(1,2) if half else F(1)
        rr = [r0+i for i in range(22)]
        votes = {r for r in rr if sum(passes(r,half,s) for s in shifts)%2}
        for j in (1,2,3):
            p = [x,spins[j]]
            q = [spins[t] for t in (1,2,3) if t!=j]
            m,n = p[1]-p[0],q[1]-q[0]
            if m%1 and n%1:
                continue
            if m%1 or not half and n<m:
                m,n,p,q = n,m,q,p
            assert m%1==0
            left = {abs(n-m+1+2*i) for i in range(int(m))}
            right = {r for r in rr if passes(r,half,sum(p)-sum(q))}
            assert left ^ right == votes
            rows+=1
        lead = spectrum(half,shifts,1)[0]
        if half:
            assert lead==(F(1,2) if y-x>w-z else F(1))
            ds,H = cost(shifts)
            assert ds==[abs(b-(d-c))//2, (b+d-c)//2,(d+c-b)//2]
            assert H>=harmonic(d-1)
            assert (H==harmonic(d-1)) == (min(b,d-c)==0 and max(b,d-c)==1)
            if lead==F(1,2) and H<=2:
                wins[b,c,d]=H
        else:
            balanced = sum(x+spins[j]==sum(spins)/2 for j in (1,2,3))
            assert lead==2-balanced%2
        sets+=1
    assert wins=={(1,1,1):0,(1,2,2):1,(1,3,3):F(3,2),(1,4,4):F(11,6),(2,2,3):2}
    print("PASS.",sets,"patterns and",rows,"permitted pairings, 22 angular frequencies.")
    print("All outer diameters 0 to 8 by halves. The first five patterns and all")
    print("fixed-diameter minima in this range match the sorted-spin formulas.")


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("outer",type=F,nargs="*")
    ap.add_argument("--levels",type=int,default=10)
    ap.add_argument("--check",action="store_true")
    args=ap.parse_args()
    if args.check:
        check()
        if not args.outer:
            for vs in ([31,32,32,32],[31,32,32,33],[31,32,32,34],[31,32,33,33]):
                print("\nTwice the four spins",*vs)
                show([F(v,2) for v in vs],args.levels)
    if args.outer or not args.check:
        if args.levels<1 or len(args.outer)!=4:
            ap.error("Supply four outer spins and a positive level count, or use --check.")
        show(args.outer,args.levels)
