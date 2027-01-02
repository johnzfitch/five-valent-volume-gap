"""Lemma 8.3 of "The Sharp Gap with a Repeated Outer Spin". All roundings are upward."""
from math import isqrt
from fractions import Fraction as F
if not __debug__:raise RuntimeError("enable assertions")

K=10**8

# Strip a factor from gamma(t/2), namely
# sqrt(pi) at odd t and 1/sqrt(pi) at even t, then bound pi outwards.
g=[F(1),F(1,2)]
for t in range(2,800):g.append(g[-2]*F(t,t-1))
def sharp(a,b,c):
    factor=F(157,50) if a%2 else F(7,22)
    return 1+K//(factor*4*g[a]*g[b]*g[c]*g[a+b+c+1])

def price(l,h):
    r=min(l-1,h-1)
    I=max(sharp(2*l-2,0,2*h-1),sharp(2*(l-1-r),2*r,2*h-1-2*r))
    T=sum(2*(2*r+1)*sharp(2*(l-r)-1,2*r+1,2*(h-r)-2)
           for r in range(min(l,h)))
    return I,T

def inv(a,b,c):
    # ceiling of 1/D^2 in units of 1/K, via the square root lower bound
    return 1+isqrt(16*K*K//((2*a+1)*(2*b+1)*(2*c+1)*(2*(a+b+c)+3)))

def cost(l,h):
    return sum(2*(2*r+1)*inv(2*(l-r)-1,2*r+1,2*(h-r)-2)
               for r in range(min(l,h)))

def increment(i,h):
    r=min(i,h-1)
    return max(inv(2*i,0,2*h-1),inv(2*(i-r),2*r,2*h-1-2*r))

def verify(limit=2400):
    diag=[cost(m,m) for m in range(limit+1)]
    maxprod=0
    for h in range(3,limit+1):
        I=0
        for l in range(1,limit+1):
            I+=increment(l-1,h)
            m=min(h,l)
            maxprod=max(maxprod,isqrt((diag[m]*I)**2*m//max(h,l))+1)
    print('Upper product using diagonal and line sums',maxprod,'over',K*K)
    for M in range(19,limit+1):
        if maxprod*2*(1+(2*M).bit_length())*57**2 < K*K*M*25**2:
            print('Product alone suffices from',M,flush=True)
            break
    else:raise AssertionError()
    m0=M
    for M in range(m0,limit+1):
        assert maxprod*2*(1+(2*M).bit_length())*57**2 < K*K*M*25**2
    worst=F(0)
    for h in range(3,m0-16):
        I=0;arr=[]
        for l in range(1,m0):
            delta,T=price(l,h)
            I+=delta
            arr.append(T*I)
        for M in range(h+16,m0):
            b=sum(1+v*(4*l*l-1)//(l*l*(M*M-l*l)*K)
                  for l,v in enumerate(arr[:M-1],1))
            if b>worst:
                worst=b
                where=M,h
    print('Direct end',where,worst,'over',K)
    assert worst*57**2<K*25**2
if __name__=='__main__':verify()
