"""Long-strip phase roots for fixed records. Uses the physical outer spins.

Examples
    python -I -B levels.py 15.5 16 16 17 --length 11.35
    python -I -B levels.py 16 16 16 18 --length 12 --waves 4 --indices 2
    python -I -B levels.py
These floating predictions are asymptotic in L after the spin limit.
No threshold for an individual pattern is asserted by the calculator.
"""
from fractions import Fraction
from math import pi, exp
from argparse import ArgumentParser
from scipy.special import loggamma, digamma
from scipy.optimize import brentq


def pattern(spins):
    doubles = sorted(2*Fraction(s) for s in spins)
    if len(doubles) != 4 or min(doubles) <= 0 or any(a.denominator != 1 for a in doubles):
        raise ValueError("Use four positive physical spins with integral doubles.")
    x,y,z,w = map(int,doubles)
    m,n = (y-x)/2, (w-z)/2
    k = (x+y-z-w)/2
    if m%1:
        if n%1:
            # Two outer legs of each residue. Pair equal residues.
            order = sorted([x,y,z,w],key=lambda a:a%2)
            x,y,z,w = order
            m,n,k = (y-x)/2,(w-z)/2,(x+y-z-w)/2
        else:
            m,n,k = n,m,-k
    if n%1==0 and m>n:
        m,n,k = n,m,-k
    assert m%1==0 and n%1==k%1
    return (m+n,m-n,k)


def record(r,j,L,ds):
    def odd(d):
        a,b = (1+d-r)/2, (1+d+r)/2
        return sum(x<=0 and x%1==0 for x in (a,b))
    delta = sum(map(odd,ds))%2
    beta = 2*pi*r*(j-delta/2)
    terms = []
    for sign in (-1,1):
        terms.append((2,max(1+sign*r,-sign*r),1))
        for d in ds:
            a = (1+abs(d)+sign*r)/2
            terms.append((-1,max(a,1-a),.5))
    def phase(p):
        return sum(A*loggamma(x+1j*h*p).imag for A,x,h in terms)
    def derivative(p):
        return sum(A*h*digamma(x+1j*h*p).real for A,x,h in terms)
    slope = derivative(0.)
    if L+slope<=0:
        raise ValueError("The selected length is too short for this expansion.")
    p = brentq(lambda s:L*s+phase(s)-beta/(2*r),0,max(8.,4*beta/r),xtol=1e-15)
    a = r+1j*p
    tau = ds[0]*ds[1]*ds[2]
    shift = exp(-L)*tau*((1/(a*a-1)).imag-
                          2*r*(a/(a*a-1)**2).imag/(L+derivative(p)))
    return beta/pi,slope,2*r*p,shift


def table(spins,L,waves,indices):
    ds = pattern(spins)
    print("Spins",*spins,"  L",L,"  D",*sorted(map(abs,ds)),"  signed product",ds[0]*ds[1]*ds[2])
    print("    r   j   beta/pi    length shift      phase root    first exp term      corrected")
    for l in range(waves):
        r = l+1-ds[2]%1
        for j in range(1,indices+1):
            beta,slope,y,d = record(r,j,L,ds)
            print(f"{r:5.1f} {j:3d} {beta:9.2f} {slope:15.10f} {y:15.10f} {d:17.8g} {y+d:14.10f}")


def demo():
    for spins in [(16,16,16,16),(15.5,16,16,16.5),(15.5,16,16,16),
                  (16,16,16,18),(14,16,16,16),(15.5,16,16,17)]:
        table(spins,12,2,1)
    ds = pattern((15.5,16,16,17))
    for corrected in (0,1):
        def difference(L):
            _,_,a,b = record(.5,1,L,ds)
            _,_,c,d = record(1.5,1,L,ds)
            return a-c+corrected*(b-d)
        tag = "With first exponential correction" if corrected else "Phase alone"
        print(tag,"crossing L",format(brentq(difference,10,13,xtol=1e-14),".11f"))
    print("Certified separately by crossing.py near 11.35253539877367")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("spins",nargs="*")
    cli.add_argument("--length",type=float,default=12.)
    cli.add_argument("--waves",type=int,default=3)
    cli.add_argument("--indices",type=int,default=1)
    args=cli.parse_args()
    if not args.spins:
        demo()
    else:
        if min(args.waves,args.indices,args.length)<=0:
            cli.error("Use positive waves, indices and length.")
        table(args.spins,args.length,args.waves,args.indices)
