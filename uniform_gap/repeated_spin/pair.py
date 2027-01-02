"""Section 9.4 of "The Sharp Gap with a Repeated Outer Spin".
Integer boxes and exact rational tests at single sites."""
from fractions import Fraction as F
from math import isqrt
from collections import Counter
from functools import lru_cache
if not __debug__: raise RuntimeError("enable assertions")
stats=Counter()

@lru_cache(None)
def g(t):
    # gamma(t/2), stripping pi^{-1/2} for even t, pi^{1/2} for odd t
    assert t>=0
    x=F(1,2) if t%2 else F(1)
    for j in range(2+t%2,t+1,2):
        x*=F(j,j-1)
    return x

def check_quad(d,p,q,m,n,h):
    # d+p(M^2-1/4)+q(N^2-1/4) >= m*M+n*N on M>=16, N>=17.5,
    # M-N<=h, N-M<=4h+2
    y=F(35,2)
    M=max(F(16),m/(2*p))
    N=max(y,n/(2*q))
    if M>N+h:
        N=max(y,(m+n-2*p*h)/(2*(p+q)))
        M=N+h
    elif N>M+4*h+2:
        M=max(F(16),(m+n-2*q*(4*h+2))/(2*(p+q)))
        N=M+4*h+2
    return d-(p+q)/4 + M*(p*M-m)+N*(q*N-n)>=0

def exact(a,b,c):
    l=(a+b)//2
    w=(a+c+1)//2
    h=(b+c+1)//2
    if w<2 or h<3:return
    stats['sites']+=1
    stats['max a']=max(stats['max a'],a)
    stats['max b']=max(stats['max b'],b)
    stats['max c']=max(stats['max c'],c)
    z=F(2*l+1,2)
    H=h+F(1,2)
    d=h*l+F(w+h,2)
    p=(w+h)/(4*z*(z*z-1))
    q=F(2*l,w*(w*w-1))
    S=F(157,50)*4*g(a)*g(b)*g(c)*g(a+b+c+1)
    t=F(23,5)*H/S
    assert check_quad(d,p,q,2*t,t,h),(a,b,c,1)
    x=y=F(0)
    for r,s in [(-1,-1),(1,1),(-1,1),(1,-1)]:
        if c-s<0:continue
        f0=2*g(a+r)*g(a+b+c+1+r)
        f=f0*F(7,22)
        P=f*2*g(b+s)*g(c-s)
        alpha=a+r+2*h-f
        amin=a+r+2*h-f0*F(50,157)
        beta=c-s+1
        if r==s:
            x+=abs(alpha+beta)*F(l+max(r,0),2*l+1)/P
        else:y+=max(abs(alpha-beta),abs(amin-beta))/(2*P)
    assert check_quad(d,p,q,F(13,5)*x,F(13,5)*y,h),(a,b,c,2)

def cell(A,B,C):
    a,A0=A;b,B0=B;c,C0=C
    if A0+C0<3 or B0+C0<5:return
    # l,w,h are lower endpoints. L,W,H upper endpoints of l,w,2(h+.5).
    l=(a+b)//2
    w=max(2,(a+c+1)//2)
    h=max(3,(b+c+1)//2)
    L=(A0+B0)//2
    W=(A0+C0+1)//2
    H=B0+C0+2
    Z=2*L+1
    # D is 4 times a lower bound on D^2, using gamma inequalities
    D2=min((2*x+1)*(2*y+1)*(2*t+1)*(2*(x+y+t)+3)
           for x,y,t in [(a,b,c),(a-1,b-1,c+1),(a+1,b+1,max(0,c-1)),
                         (a-1,b+1,max(0,c-1)),(a+1,b-1,c+1)])
    # For c=0 the next possible c before subtracting one is two.
    if c==0:
        D2=min((2*x+1)*(2*y+1)*(2*t+1)*(2*(x+y+t)+3)
               for x,y,t in [(a,b,c),(a-1,b-1,1),(a+1,b+1,1),
                             (a-1,b+1,1),(a+1,b-1,1)])
    D=isqrt(D2*1024**2)
    # d >= d2/2, p+q >= num/den
    d2=2*h*l+w+h
    k=Z*(Z*Z-4); t=W*(W*W-1)
    den=k*t
    num=2*(w+h)*t+2*l*k
    # D/(4*1024) (d2/2+num/den*(R^2-1/4)) >= (26/5)*(H/2)*(3R+2H)
    aa=20*D*num
    bb=26*2*1024*4*den*H
    cc=5*D*(2*d2*den-num)-2*H*bb
    if 32*aa>=3*bb:
        ok=(256*aa-48*bb+cc>=0)
    else:ok=(4*aa*cc>=9*bb*bb)
    if ok:
        stats['boxes']+=1
        return
    args=[A,B,C]
    t=max(range(3),key=lambda t:F(args[t][1]+2,args[t][0]+2))
    x,y=args[t]
    if x==y:
        exact(a,b,c)
        return
    i=x+2*((y-x)//4)
    args[t]=(x,i)
    cell(*args)
    args[t]=(i+2,y)
    cell(*args)

def tail():
    # Lower bound for s=z and l<36 in the infinite sector, divided by h^2.
    for l in range(1,36):
        z=2*l+1
        v=F(199,100)*F(isqrt((4*l-3)*10**8),20000)
        p=F(499*8,1000*z*(z*z-4))
        assert v*(l+F(999,1000)+p*F(1023,4))>=F(26,5)*F(401,100)
        assert v*32*p>=F(26,5)*F(3,40000)
if __name__=='__main__':
    tail()
    cell((1,99999),(1,99999),(0,100000))
    print(dict(stats))
