"""Exact controls for Six coefficients of one level. Standard library only.
All arguments to psi() are in ordinary spin units, including at poles.
A pair encodes rational part and coefficient of log(2) or zeta(3).
For psi we subtract the common -gamma. For C we omit +gamma.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import factorial

if not __debug__:
    raise ValueError("This check requires assertions.")


def scale(x, a):
    return tuple(x*i for i in a)


def plus(*pairs):
    return tuple(map(sum, zip(*pairs)))


@cache
def psi(x, h=0):
    """Finite part of psi^(2h)(x) divided by (2h)!."""
    x = Q(x)
    assert (2*x).denominator == 1 and h >= 0
    if x < Q(1, 2):
        return psi(1-x, h)
    half = x.denominator == 2
    power = 2*h+1
    const = (-2*int(half) if not h else
             -(2**power-1 if half else 1))
    start = Q(1, 2) if half else Q(1)
    return sum((1/(start+j)**power for j in range(int(x-start))), Q()), Q(const)


def g(r, d, h=0):
    return scale(Q(1, 2), plus(*(psi((1+d+e*r)/2, h) for e in [-1, 1])))


def phi(r, D, h=0):
    """phi^(2h+1)(0) with the shared -gamma suppressed at h=0."""
    r = Q(r)
    v = plus(scale(2, plus(psi(r,h),psi(r+1,h))),
             scale(-Q(1, 4**h), plus(*(g(r,Q(d),h) for d in D))))
    return scale((-1)**h*factorial(2*h), v)


def cost(r,D):
    return scale(-1,phi(r,D))


def cubic(r,D):
    return scale(Q(1,24*r*r),phi(r,D,1))


def check_fits():
    # Entries are the eight proposed extra lengths, omitting -gamma.
    rows = [((0,0,0),1,2,0), ((0,1,1),1,0,4), ((0,1,2),1,Q(1,2),2),
            ((0,2,2),1,1,0), ((0,0,2),1,Q(3,2),0), ((1,1,1),2,Q(7,2),0),
            ((1,1,1),2,Q(7,2),0), ((1,2,2),2,Q(11,6),4)]
    for D,r,p,l in rows:
        assert phi(r,D)==(p,l)
    print("All eight fitted lengths match exactly.")
    d1,d2=(Q(3,2),)*3, (Q(1,2),Q(5,2),Q(5,2))
    t=Q(1,2)
    assert cost(t,d1)==cost(t,d2)==(-1,5)
    assert cubic(t,d1)!=cubic(t,d2)
    print("Shared half-odd cost, distinct cubic terms.",cubic(t,d1),cubic(t,d2))
    n=0
    for parity in [0,1]:
        for rr in range(2-parity,41,2):
            for m,n2,k2 in product(range(6),range(parity,16,2),range(-12+parity,13,2)):
                r,n0,k=Q(rr,2),Q(n2,2),Q(k2,2)
                signed=(m+n0,m-n0,k)
                D=tuple(map(abs,signed))
                h=sum((d-r)%2==0 for d in D)
                assert phi(r,D,1)[1]==(50 if parity else Q(13,2)-3*h)
                assert cost(r,D)[1]==(5 if parity else -2*h)
                assert g(r,m-n0)==g(r,n0-m) and g(r,k)==g(r,-k)
                n+=1
    print(n,"gamma recurrence checks including signed shifts.")


def dot(b,x):
    return b[0]+b[1]*x


def interval(b,xlo,xhi):
    return sorted((dot(b,xlo),dot(b,xhi)))


def atan_bounds(n):
    # Two consecutive partial sums for arctan(1/n).
    u=sum(Q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(10))
    return u, u+Q(1,21*n**21)


def check_tie():
    D=(5,5,35)
    bins={}
    smaller=0
    for r in range(1,49):
        bit=sum(r>d and (r-d)%2 for d in D)%2
        for j in range(1,1+(48//r+bit)//2):
            a=r*(2*j-bit)
            assert a<=48
            if a<48:
                smaller+=1
            else:
                bins[r]=cost(r,D)
    assert smaller==82 and bins[8]==bins[6]==(Q(-1749986569,465585120),0)
    # log(2) = 2 atanh(1/3). Bound all omitted denominators by 1.
    ll=2*sum(Q(1,(2*i+1)*3**(2*i+1)) for i in range(16))
    lu=ll+Q(9,4*3**33)
    order=[48,24,12,8,6,4,3,2,1]
    assert set(bins)==set(order)
    for i,(r,s) in enumerate(zip(order,order[1:]),smaller+1):
        if (r,s)==(8,6):
            assert i==86
        else:
            assert interval(bins[r],ll,lu)[1]<interval(bins[s],ll,lu)[0]
    print("At a/pi=48 ordered by length with one unresolved tie",order)
    print("Ranks 86,87. C-gamma =", bins[8][0])
    N=512
    z=sum(Q(1,j**3) for j in range(1,N+1))
    zl,zu=z+Q(1,2*(N+1)**2),z+Q(1,2*N**2)
    b6,b8=cubic(6,D),cubic(8,D)
    for r,b,k in [(6,b6,-576),(8,b8,-30)]:
        bl,bu=interval(scale(10**6,b),zl,zu)
        assert k<bl<bu<k+1
        print("10^6 b",r,"between",k,"and",k+1,"   b =",b[0],"+",b[1],"zeta(3)")
    dl,du=interval(plus(b8,scale(-1,b6)),zl,zu)
    # Machin identity.
    f,g0=atan_bounds(5)
    a,b=atan_bounds(239)
    pl,pu=16*f-4*b,16*g0-4*a
    lo,hi=(48*pl)**3*dl,(48*pu)**3*du
    assert 1874<lo<hi<1875
    print("Coefficient of (L-C)^-4 in sigma(6,4)-sigma(8,3)")
    print("strictly between",lo.numerator*1000//lo.denominator,"/ 1000 and",
          1+hi.numerator*1000//hi.denominator,"/ 1000.")
    print("Rank 86 is (8,3). Rank 87 is (6,4).")


if __name__=="__main__":
    check_fits()
    check_tie()
    print("All exact checks passed.")
