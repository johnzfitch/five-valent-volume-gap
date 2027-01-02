"""Section 10.4 of "The Sharp Gap with a Repeated Outer Spin": n = 1/2.
All computations use integers or fractions."""
from fractions import Fraction as F
from math import isqrt
from collections import Counter
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from pair import g

if not __debug__:raise RuntimeError("enable assertions")
stats=Counter()
exceptions=set()

def ok(p,x,d):
    # p M^2 - x M + d >= 0 from M=16 on
    if p<=0:return False
    if 32*p>=x:return 256*p-16*x+d>=0
    return 4*p*d>=x*x

def site(i,j,r):
    h=r+j
    if h<3:return
    l=r+i
    w=i+j+1
    stats['leaves']+=1
    for name,k in [('i',i),('j',j),('r',r)]:
        stats['max '+name]=max(stats['max '+name],k)
    a=2*i+1;b=2*r-1;c=2*j
    z=l+F(1,2)
    H=h+F(1,2)
    ds=4*F(157,50)*g(a)*g(b)*g(c)*g(a+b+c+1)
    eta=F(2,(j+1)*(j+2))
    def t(k):return F(2,k+1)-F(2,h+1)
    for larger in (False,True):
        def s(k):return F(k,k+1) if larger else F(0)
        theta=F(1,2) if larger else F(0)
        f=(2*(w+h)-t(j)-s(j))/(8*z*(z*z-1))
        p=f+eta*(F(1,2*i+1)-theta)*F(l*l,4*l*l-1)
        q=eta*(theta-F(1,2*i+2))/4
        d=(h*l+F(w+h,2)-(t(j)+s(j))*z/2+(t(j)-s(j))*w/2
           -f/4-(p-f)*l*l-q*(w+F(1,2))**2)
        if w==1:
            add=(2*l-t(j)+s(j))/4
            q+=add
            d-=add/4
        x=y=F(0)
        for u,v in [(-1,-1),(1,1),(-1,1),(1,-1)]:
            if c<v:continue
            f0=2*g(a+u)*g(a+b+c+1+u)
            f=f0*F(7,22)
            dp=f*2*g(b+v)*g(c-v)
            k=j+(v==-1)
            alpha=a+u+2*h-f-t(k)
            low=a+u+2*h-f0*F(50,157)-t(k)
            beta=c-v+1-s(k)
            assert low>=0 and beta>=0
            if u==v:
                x+=(alpha+beta)*F(l+max(u,0),2*l+1)/dp
            else:
                y+=max(abs(alpha-beta),abs(low-beta))/(2*dp)
        x=F(13,10)*x+4*H/ds
        y=F(13,10)*y+2*H/ds
        d-=33/ds
        assert p+q>0
        # For N>=M or N<=M respectively drop q*(N^2-M^2) if nonnegative.
        if (larger or q<=0) and ok(p+q,x+y,d-(4*H*y if larger else 0)):continue
        stats['refinements']+=1
        for u in (range(1,8*h+4,2) if larger else range(1-2*h,0,2)):
            delta=F(u,2)
            xx=x+y-2*q*delta
            dd=d+q*delta**2-y*delta
            if ok(p+q,xx,dd):continue
            M=max(16,l+1,(34-u)//2,w+(2-u)//2)
            while True:
                v=(p+q)*M*M-xx*M+dd
                if v>=0 and 2*(p+q)*M>=xx:break
                if v<0:exceptions.add((h,M,2*M+u))
                M+=1

def box(I,J,R):
    i,U=I;j,V=J;r,B=R
    if V+B<3:return
    h=max(3,r+j);H=F(2*(B+V)+1,2)
    l=r+i;L=B+U
    w=i+j+1
    z=l+F(1,2); Z=L+F(1,2)
    # Unconditional lower estimate on the five adjacent gamma products.
    a=2*i+1;b=2*r-1;c=2*j
    D2=min((2*x+1)*(2*y+1)*(2*t+1)*(2*(x+y+t)+3)
            for x,y,t in [(a,b,c),(a-1,b-1,c+1),(a+1,b+1,max(1,c-1)),
                            (a-1,b+1,max(1,c-1)),(a+1,b-1,c+1)])
    D=F(isqrt(D2*1024**2),4096)
    # W >= (h-1)z + f(M^2-1/4) plus the gradient contribution.
    f=F(w+h-1)/(4*Z*(Z*Z-1))
    eta=F(2,(j+1)*(j+2))
    gain=F(1,2*(V+1)*(V+2)*(2*U+1)*(2*U+2))
    bad=F(1,2*(j+1)*(j+2)*(2*i+1)*(2*i+2))
    x=max(abs(2*r-2*V-3),abs(2*B-2*j-3))*(2*(B+V)+4*U+3)
    d=(h-1)*z-f/4-bad*L*L-eta*x/32
    p=f+gain-eta/(8*(4*l*l-1))
    if ok(p*D,F(72,5)*H,d*D-F(96,5)*H*H):
        stats['boxes']+=1
        return
    args=[I,J,R]
    k=max(range(3),key=lambda t:F(args[t][1]+1,args[t][0]+1))
    X,Y=args[k]
    if X==Y:
        site(i,j,r)
        return
    mid=(X+Y)//2
    args[k]=(X,mid);box(*args)
    args[k]=(mid+1,Y);box(*args)

def tail():
    for l in range(1,1000):
        z=l+F(1,2)
        v=F(199,100)*F(isqrt((4*l-3)*10**8),20000)
        p=F(49,100)/(z*(z*z-1))
        assert v*(F(99,100)*z+p*F(1023,4))>=F(24,5)*F(401,100)
        assert 32*v*p>=F(72,5)*F(2,10**10)

def run():
    tail()
    n=10**10
    box((0,n),(0,n),(1,n))
    print(dict(stats))
    print('exceptions',len(exceptions))
    for h in sorted(set(k for k,m,t in exceptions)):
        a=[m for k,m,t in exceptions if k==h]
        print(h,len(a),min(a),max(a))
def finite():
    from inertia import count
    total=largest=0
    for h,M,T in sorted(exceptions):
        p=(M-1,M-1,(T-3)//2,(T-1)//2,2*h-1)
        n,r,size=count(p,'4.56',1)
        assert n==r,(p,n,r)
        total+=size
        largest=max(largest,size)
    print('inertia passed',len(exceptions),'total sites',total,'largest',largest)
if __name__=='__main__':
    run()
    finite()
