"""Exact controls for the identities in inverse.tex, crossing.tex and phase.tex."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
from runpy import run_path
from sympy import Rational, symbols, diff, factor, expand, log, sqrt

if not __debug__:
    raise RuntimeError("Use assertions for the algebra checks.")


def check_period():
    X,u,v,k,l,a = symbols("X u v k l a")
    V = ((u+v)**2-1)/(8*(X-1))-((u-v)**2-1)/(8*(X+1))
    assert factor(4*X*V+2*(X**2-1)*diff(V,X)-u*v)==0
    p=lambda l:u*v/(2*(1-2*l))
    q=lambda l:(l*(l-1)+u*v*p(l)/2+(u*u+v*v-1)/4)/(4-4*l)
    assert factor(p(l)-p(l+1)-u*v/(1-4*l*l))==0
    c=q(l)-q(l+1)-(p(l)-p(l+1))*p(l)
    w=(2*l-1)**2
    assert factor(c*(k*k-w)+(w-u*u)*(w-v*v)*(w-k*k)/(16*l*(l-1)*w))==0
    print("PASS. Period commutator, Jacobi diagonal and three-factor edge product.")


def check_phase():
    # Independent first-order calculation at both ends with leading
    # Laurent coefficients fixed at one. The period-average proof
    # in the paper bypasses these individual connection terms.
    x,u,v,k = symbols("x u v k")
    d=u*v
    t1=(u-x-1)*(v-x-1)/(x*(x+1))
    t2=(1-x)*(2-x)/((u+1-x)*(v+1-x))
    B=((x-1)**2-u**2)*((x-1)**2-v**2)/(2*x*(x-2)*(x-1)**2)
    left=k*(t1/(2*(1+x))+B*t2/(1-x)+d/(2*(x+1)**2))
    m1=lambda x:k/2/(x+1)
    m2=lambda x:(k/2*m1(x)+Rational(1,4))/(2*(2+x))
    b=k/(1-x**2)
    c=(m2(x)-m2(x-2)-b*m1(x))/4
    right=d*(4*(x-1+k)/(8*(x-1)*x)/(1-x)+c/(x+1)*8*(x+1)*(x+2)/(x+1+k)
             -m1(x-2)/(1-x))
    h=right-left
    assert factor(h-h.subs(x,-x)+2*diff(k*u*v/(x*x-1),x))==0
    print("PASS. Rational simplification of two first-order connection variations.")


def check_ode():
    z,a,D,H = symbols("z a D H",positive=True)
    def op(y):
        return expand(z*(z+1)*diff(y,z,2)+(2+5*z/2)*diff(y,z)
                      +(Rational(1,2)-a-D*z-H*z*z)*y)
    j=symbols("j",integer=True)
    f=z**Rational(3,4)*z**j
    assert factor(z*(z+1)*diff(f,z,2)+(z+Rational(1,2))*diff(f,z)
                  -(Rational(3,16)/z+a+Rational(1,16)+D*z+H*z*z)*f
                  -z**Rational(3,4)*op(z**j))==0
    y=z**j
    assert factor(op(y*log(z))-log(z)*op(y)-2*(1+z)*diff(y,z)
                  -(1/z+Rational(3,2))*y)==0
    print("PASS. Regular upper corner equation and logarithmic source term.")


def check_patterns():
    here = Path(__file__).resolve().parent
    data=run_path(str(here.parent/"spectrum.py"))
    levels=run_path(str(here/"levels.py"))
    seen={}
    for b,c,d in combinations_with_replacement(range(17),3):
        spins=[F(1+i,2) for i in (0,b,c,d)]
        half,shifts=data["label"](spins)
        u,v,k=map(F,levels["pattern"](spins))
        ell,h,top=F(b,2),F(c-b,2),F(d-c,2)
        ds=tuple(sorted(map(abs,(u,v,k))))
        assert ds==tuple(sorted(map(abs,shifts)))==(abs(ell-top),ell+top,ell+top+2*h)
        assert k*u*v==ds[2]*ds[1]*(top-ell)
        assert (ds,k*u*v) not in seen
        seen[ds,k*u*v]=(b,c,d)
        for i in range(22):
            r=i+1-F(half,2)
            order=sum(q<=0 and q.denominator==1 for d0 in (u,v,k)
                      for q in ((1+d0-r)/2,(1+d0+r)/2))
            assert order%2==sum(data["passes"](r,half,s) for s in shifts)%2
            six=[(1+abs(d0+sign*r))/2 for d0 in ds for sign in (1,-1)]
            rec=[]
            while six:
                x=2*max(six)-1-r
                rec.append(x)
                six.remove((1+abs(x+r))/2)
                six.remove((1+abs(x-r))/2)
            assert tuple(reversed(rec))==ds
    print("PASS.",len(seen),"patterns, 22 frequencies each. Parities, signed products,")
    print("paired distances, pole reconstruction and injectivity through diameter 8.")


if __name__=="__main__":
    check_period()
    check_phase()
    check_ode()
    check_patterns()
