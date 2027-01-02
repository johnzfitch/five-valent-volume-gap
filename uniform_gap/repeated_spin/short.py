"""Section 4.3 of "The Sharp Gap with a Repeated Outer Spin": an outer spin 1/2.
Doubled spins b,d, m=2(C-B), t=2(J-D), j=2J."""
from functools import lru_cache
from collections import Counter
from math import isqrt
from flint import fmpz as Z
if not __debug__:raise RuntimeError("Assertions required.")

@lru_cache(None)
def penalty(r,s,j,tail):
    # strictly above 100000 * 2.462 / (lower weight)
    den=(2*r+1)*(2*s+1)*(2*j+2*r+3)*(2*j-2*s+1)
    top=4*j*j
    if tail:
        den=min(den,(2*r+1)*(2*s+1)*top)
    return 1+isqrt(246200**2*top//den)

@lru_cache(None)
def links(b,m):
    # m=2(C-B), i=ell-(C-B)
    return [(0,1)]+[(i*(b+1-i)*(m+i)*(m+b+1+i),(m+2*i)**2-1) for i in range(1,b+1)]

def check(b,m,t,d,tail):
    j=d+t
    assert j>=1 and d>=b+m and (m+1-t)%2==0
    first=max(m,abs(t)-1) # t=0 gives first=m>=1
    last=min(m+2*b,j+d+1)
    if first>last:return 'empty'
    low=(first-m)//2
    high=(last-m)//2
    full= (m>=abs(t)+1 and m+2*b<=j+d-1)
    if tail:assert m+2*b<=j+d-1
    n=high-low+1
    if n<2 and not full:return 'empty'
    def entry(i,e):
        r=(m+2*i+e-t)//2
        s=m+2*i-r
        if min(r,s,j-s)<0:return None
        return penalty(r,s,j,tail)
    mx=0
    for e in (-1,1):
        for i in {low,low+1,high,high-1}:
            if low<=i<=high:mx=max(mx,entry(i,e) or 0)
    if mx<=(99999 if full else 63600):return 'norm'
    x=links(b,m)
    neg=0
    count=[0,0]
    # Padded inverse of the preceding pivot has entries l,z,h divided by w.
    l=z=h=Z(0)
    w=Z(1)
    for i in range(low,high+1):
        mask=0
        num,den=x[i]
        S=100000*den
        k=100000*num
        for e in (-1,1):
            p=entry(i,e)
            if p is None:continue
            assert p<=mx
            mask+=1 if e==-1 else 2
            count[((m+2*i+e-t)//2)%2]+=1
            if e==-1:A=p*den*w-k*l
            else:C=p*den*w-k*h
        assert mask
        if mask==3:
            B=-S*w-k*z
            delta=A*C-B*B
            assert delta
            neg+=1 if delta<0 else 2*int((A<0)!=(w<0))
            w,rem=divmod(delta,w)
            assert not rem
            l,z,h=S*C,-S*B,S*A
        else:
            f=A if mask==1 else C
            assert f
            neg+=int((f<0)!=(w<0))
            l=z=h=Z(0)
            if mask==1:l=S*w
            else:h=S*w
            w=f
    expected=min(count)-int(full and b%2==1)
    assert neg<=expected
    return 'pivots' if neg==expected else 'exception'

def run(bmax):
    stats=Counter()
    failed=[]
    for b in range(1,bmax+1):
        for m in range(0,32):
            for t in range(-31-m%2,33,2):
                d0=max(b+m,1-t)
                end=max(d0,(m+2*b-t+1)//2)
                for d in range(d0,end+1):
                    code=check(b,m,t,d,d==end)
                    stats[code]+=1
                    if code=='exception':failed.append((b,m,t,d,d==end))
    assert failed==[(2,0,-1,3,True),(2,0,1,2,True)]
    print("Every block except the two explicit families passes.")
    for k in sorted(stats):print(k,stats[k])
    print("total",sum(stats.values()))
    print("explicit tails in doubled coordinates (B, C-B, J-D, first D)")
    for row in failed:print(row[:-1])

if __name__=="__main__":run(127)
