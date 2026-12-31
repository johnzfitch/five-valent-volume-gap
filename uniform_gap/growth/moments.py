"""An independent rational evaluation of the half-strip quotient.

Use x=sin(t/2)^2 and divide F by sqrt(x). Angular integration uses
arcsine moments. Radial integration uses exact polynomial interpolation
at positive integers, including extrapolation well outside each cell.
"""
from math import comb
from pathlib import Path
from flint import fmpq as Q, fmpz_poly as Z, fmpq_poly as Poly
if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def weights(count,lo):
    # Integrate the Lagrange cardinal polynomials over [lo,lo+1].
    w=Z([0,1])
    full=Z([1])
    for i in range(1,count+1):
        full*=w-i
    mass=[Q((lo+1)**(i+1)-lo**(i+1),i+1) for i in range(count)]
    out=[]
    for i in range(1,count+1):
        p=full//(w-i)
        out.append(sum(a*b for a,b in zip(mass,p.coeffs()))/p(i))
    assert all(sum(c*(i+1)**j for i,c in enumerate(out))==mass[j]
               for j in range(count))
    return out


def check():
    src=Path(__file__).with_name("trial.txt")
    lines=[list(map(int,r.split())) for r in src.read_text().splitlines()]
    n,d,b=lines[0]
    assert (n,d,b)==(64,36,10) and len(lines)==1+(b+1)*(d+1)
    x=Z([0,1])
    # sin((j+1/2)t) / sin(t/2)
    modes=[Z([1]),3-4*x]
    for j in range(2,n):
        modes.append(2*(1-2*x)*modes[-1]-modes[-2])
    mats=[]
    for row in lines[1:]:
        assert len(row)==n
        mats.append(sum(a*p for a,p in zip(row,modes)))
    x=Poly(x)
    # (1/pi) integral from 0 to pi of x^j.
    moments=[Q(comb(2*j,j),4**j) for j in range(2*n+16)]
    def mean(f):
        assert f.degree()<len(moments)
        return sum(a*b for a,b in zip(moments,f.coeffs()))
    count=2*(d+9)
    wt=[weights(count,h) for h in (0,1)]
    left=Poly()
    mass=cost=Q(0)
    for cell in range(b+1):
        h=int(cell<b)
        m=2**min(cell+1,b)
        # Clenshaw for V/sqrt(x), with its radial derivative.
        def at(w):
            y=2*(w-h)-1
            p=q=s=t=Z()
            j=cell*(d+1)
            for k in range(j+d,j,-1):
                p,q,s,t=2*y*p-q+mats[k],p,4*p+2*y*s-t,s
            a=y*p-q+mats[j]
            da=2*p+y*s-t
            scale=Q(w**2,(1+h)**3)
            return Poly(a)*(w*scale),Poly(3*a+w*da)*scale
        assert at(1+h)[0]==left
        left=at(h)[0]
        for w,weight in enumerate(wt[h],1):
            z=Q(w,m)
            H=Poly([(1-z)**2,4*z])
            Hw=Poly([2*(z-1),4])/m
            v,dv=at(w)
            f=H**2*v
            df=2*H*Hw*v+H**2*dv
            # L F / sqrt(1-x), using the product and chain rules.
            mixed=-w*(df+2*x*df.derivative())
            potential=x*((1/z-z)/2)*(
                (2+2*(z+1/z)*(1-2*x))*f+4*z*z*v)
            mass+=weight*mean(x*f**2)/w
            cost+=weight*mean((1-x)*(mixed+potential)**2)/w
    assert not left and mass>0 and cost>0
    ratio=4*cost/mass
    assert Q(31372364472,10**10)**2<ratio<Q(31372364473,10**10)**2
    print("PASS. Arcsine moments and",count,"radial samples per interval.")
    print("3.1372364472 < quotient < 3.1372364473")
    return ratio


if __name__=="__main__":
    check()
