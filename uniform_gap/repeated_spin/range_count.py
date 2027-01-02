"""Section 5.3 of "The Sharp Gap with a Repeated Outer Spin": the list of the remaining vertices.
Every argument a,b,j,n denotes twice the corresponding spin or label. m is ordinary."""
from functools import lru_cache
from math import isqrt
from flint import fmpq as R
from math import comb
from collections import Counter

if not __debug__:raise RuntimeError('Enable assertions.')

@lru_cache(None)
def x2(b,m): # m doubled here
    return [R(0)]+[R(i*(b+1-i)*(m+i)*(m+b+i+1),(m+2*i)**2-1) for i in range(1,b+1)]

@lru_cache(None)
def weights(b,m):
    h=[(-1)**i*comb(b,i) for i in range(b+1)]
    t=[comb(b+2*m,i+m) for i in range(b+1)]
    return h,[R(abs(x),y) for x,y in zip(h,t)],[abs(x)*y for x,y in zip(h,t)]

@lru_cache(None)
def frob(b,m,y):
    h,p,q=weights(b,m)
    if (b-y)%2==0:
        j=(b-y)//2
        return sum((q[i]*p[j]+q[j]*p[i]-2*h[i]*h[j])/(2*i-2*j)**2
                   for i in range(b+1) if i!=j)/(h[j]**2)
    P=Q=H=U=R(0)
    for i in range(b+1):
        t=2*i-b+y
        P+=p[i]/(t*t)
        Q+=R(q[i],t*t)
        H+=R(h[i],t)
        U+=R(h[i],t*t)
    return (P*Q-U*U)/(H*H)

@lru_cache(None)
def cost(a,b,m):
    return max(frob(b,m,y) for y in range(a%2,a+1,2))

@lru_cache(None)
def closed(a,b,m):
    if (a-b)%2:return R(1)
    h,w,q=weights(b,m)
    return R(1,4)+max(sum(w[i]/(4*(i-v)**2) for i in range(b+1) if i!=v)/w[v]
        for v in range((b-a)//2,(b+a)//2+1))

def cells(a,b):
    # small values j=1,2,3,4 are separate
    f=cost(a,b,0)
    bound=R(57,25)**2*f
    if bound<=R(35*7,11):return
    # j=2J, mu >= 7/11*j*(j+2) (pi<22/7).
    for j in range(5,isqrt(int(11*bound/7))+1):
        if 7*j*(j+2)>=11*bound:continue
        if j%2==0 and (a-b)%2:continue
        uu=isqrt(int(16*bound/(2*j+1))+(j+1)**2)
        for m in range((uu-2)//2+1):
            # 2u+2 >= 2m+n+2
            lim=R(57,25)**2*cost(a,b,m)
            if 7*j*(j+2)>=11*lim:break
            # integral J, distinct, (B,C) in middle, (A,D) outside
            # half integral J, (B,C) are larger two of aligned three
            if j%2==0:
                if not m or a==b:continue
                lo=2*m+(b-a)+2
                hi=uu-2*m-2
            elif (a-b)%2:
                lo=1
                hi=min(b-a,uu-2*m-2)
            else:
                lo=1
                hi=uu-2*m-2
            for n in range(lo,hi+1,2):
                if (2*j+1)*((2*m+n+2)**2-(j+1)**2)>=16*lim:break
                if j>2*m+n+2*a+2*b or 2*m-n>j+2*a or n-2*m>j+2*b:continue
                if j%2==0 or 2*m+2*b-n<=j:
                    if 7*j*(j+2)>=11*R(57,25)**2*closed(a,b,m):continue
                yield m,n,j

def region(a):
    r=(a+1)//2
    # a cheap initial bound on F for large b is given in the paper.
    return range(a,2*(4*r*r+r))

if __name__=="__main__":
    for a in range(2,15):
        s=Counter()
        for b in region(a):
            for m,n,j in cells(a,b):
                s['total']+=1
                for name,v in zip(('m','n','j','b'),(m,n,j,b)):s[name]=max(s[name],v)
        print(a,dict(s),flush=True)
