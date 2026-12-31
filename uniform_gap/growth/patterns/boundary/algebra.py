"""Finite exact stress tests for the revised boundary proof. Python 3.10+.
All polynomial coefficients are rational. No imports from the manuscript or repo.
The infinite-dimensional existence, compactness and closed-range arguments
are analytic. These finite tests do not verify them.
"""
from fractions import Fraction as Q
from math import comb
from functools import lru_cache
from itertools import zip_longest

def plus(*args):
    return tuple(map(sum,zip_longest(*args,fillvalue=0)))
def times(c,p): return tuple(c*x for x in p)
def mul(p,q):
    out=[Q(0)]*(len(p)+len(q)-1)
    for j,a in enumerate(p):
        for k,b in enumerate(q):out[j+k]+=a*b
    return tuple(out)
def deriv(p):return tuple(i*p[i] for i in range(1,len(p))) or (0,)
def val(p,x):return sum(c*x**i for i,c in enumerate(p))
def binpower(p,n):
    q=(1,)
    for _ in range(n):q=mul(q,p)
    return q

@lru_cache(None)
def bound(d,j):
    # u(x)=(sech x)^k P(tanh x). Build P by the raising operators.
    k=j+Q(1,2)
    assert 0<=j<d
    p=(Q(1),)
    for r in range(j+2,d+1):
        p=plus(times(k+r-Q(1,2),(0,)+p),mul((-1,0,1),deriv(p)))
    # Check differential equation after removing (sech x)^k.
    def dx(t):return plus(mul((1,0,-1),deriv(t)),times(-k,(0,)+t))
    residual=plus(dx(dx(p)),times(d*d-Q(1,4),mul((1,0,-1),p)),times(-k*k,p))
    assert not any(residual)
    assert val(p,1)!=0 and val(p,-1)==(-1)**(d-j-1)*val(p,1)
    return p

def gram(d,i,j):
    # After z=tanh x, integral is polynomial times (1-z^2)^((i+j-1)/2).
    # Opposite parities give zero by oddness. Otherwise omit common factor pi.
    p=mul(bound(d,i),bound(d,j))
    if (i+j)%2:
        assert not any(p[::2])
        return Q(0)
    p=mul(p,binpower((1,0,-1),(i+j)//2))
    return sum(c*Q(comb(2*r,r),4**r) for r,c in enumerate(p[::2]))

def flux(d):
    # F0=s*y/R P((s^2-y^2)/R^2). At s=1 set u=y/R.
    # Integral of K*F0 is (4d^2-1) int_0^1 u^2 P(1-2u^2)du.
    p=bound(d,0)
    integral=sum(c*sum(Q(comb(i,k)*(-2)**k,2*k+3) for k in range(i+1))
                 for i,c in enumerate(p))
    assert (4*d*d-1)*integral==val(p,-1)!=0

L=15
@lru_cache(None)
def decaying(d,j):
    k=j+Q(1,2)
    c=[Q(1)]
    for l in range(1,L):
        c.append(-(d*d-Q(1,4))*sum((-1)**(r-1)*r*c[l-r] for r in range(1,l+1))/(l*(l+k)))
    # Direct residual after clearing the denominator (1+z)^2, z=exp(-2x).
    A=[l*(l+k)*v for l,v in enumerate(c)]
    assert not any(plus(mul((1,2,1),A),times(d*d-Q(1,4),(0,)+tuple(c)))[:L])
    if j<d:
        # Independently compare the exact raised polynomial with this series.
        p=bound(d,j)
        numerator=plus(*(times(v,mul(binpower((1,-1),l),binpower((1,1),len(p)-1-l)))
                         for l,v in enumerate(p)))
        power=k+len(p)-1
        den=[Q(1)]
        for l in range(1,L):den.append(den[-1]*(power+1-l)/l)
        chk=plus(times(val(p,1),mul(tuple(c),den)),times(-1,numerator))
        assert not any(chk[:L])
    return tuple(c)

def rank(rows):
    A=[list(row) for row in rows]
    r=0
    for i in range(len(A[0]) if A else 0):
        k=next((k for k in range(r,len(A)) if A[k][i]),None)
        if k is None:continue
        A[k],A[r]=A[r],A[k]
        for l in range(r+1,len(A)):
            if A[l][i]:
                A[l]=list(plus(A[l],times(-A[l][i]/A[r][i],A[r])))
        r+=1
    return r

def jump(m,n):
    # Extract odd powers in p=tanh(s/2) independently for the two half solutions.
    def col(d,e,j):
        p=bound(d,j)
        numerator=plus(*(times(v,mul(binpower((1,-1),l),binpower((1,1),len(p)-1-l)))
                         for l,v in enumerate(p)))
        power=j+Q(1,2)+len(p)-1
        inv=[1/val(p,1)]
        for l in range(1,L):inv.append(-inv[-1]*(power+l-1)/l)
        tr=mul(mul(numerator,inv),decaying(e,j))
        return ((Q(0),)*j+tr)[:n]
    left=[col(m,n,j) for j in range(m)]
    right=[col(n,m,j) for j in range(n)]
    assert left==right[:m]
    M=[list(row) for row in zip(*(left+[times(-1,p) for p in right]))]
    assert rank(M)==n and m+n-rank(M)==m

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run with assertions enabled")
    cap=12
    ngram=ncase=0
    for d in range(1,cap+1):
        for i in range(d):
            for j in range(d):
                g=gram(d,i,j)
                assert g>0 if i==j else g==0
                ngram+=1
        flux(d)
    for n in range(cap+1):
        for m in range(n+1):
            jump(m,n)
            ncase+=1
    print("Exact arithmetic. All assertions passed.")
    print("Bound-state ODEs and endpoints",bound.cache_info().currsize)
    print("Gram entries including diagonal",ngram)
    print("Critical flux integrals",cap)
    print("Decaying solutions including non-bound cases",decaying.cache_info().currsize,
          "through coefficient",L-1)
    print("Seam ranks and nullities",ncase,"for 0 <= m <= n <=",cap)

