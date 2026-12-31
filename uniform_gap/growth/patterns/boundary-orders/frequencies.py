"""The mean of one wave and the identities for a counterexample, in exact arithmetic. Standard library only.

Evolve every sine mode without using the hypergeometric recurrence, and compare
with Theorem 3.1 of Which Frequencies Can the Mean See? For Proposition 10.1,
expand the terminating growing solution and multiply out the Fourier series for
Z times F_t. No numerical boundary solve is used.
"""
from fractions import Fraction as Q
from math import factorial, prod

def rising(a,k):
    return prod(a+i for i in range(k))

def predicted(m,n,r):
    a,b=Q(1+m+n-r,2),Q(1+m-n-r,2)
    return 2*(-4)**r*rising(a,r)*rising(b,r)/factorial(r-1)**2

def potential(m,n,K):
    return [Q(j*(1-4*m*m+(-1)**j*(1-4*n*n))) for j in range(K+1)]

def evolve(V,r):
    F=[{r:Q(1)}]
    mean=[Q(0)]
    for k in range(1,len(V)):
        c={}
        for j in range(1,k+1):
            for p,f in F[k-j].items():
                a,b=abs(j-p),j+p
                c[a]=c.get(a,0)+V[j]*f/2
                c[b]=c.get(b,0)-V[j]*f/2
        mean.append(c.pop(0,0))
        F.append({p:x/(2*k*p) for p,x in c.items() if x})
    return F,mean

def scalar(V,r):
    # Check the scalar series below resonance and compatibility there.
    b=[Q(1)]
    for k in range(1,r+1):
        rhs=-sum(V[j]*b[k-j] for j in range(1,k+1))/4
        if k==r:
            assert rhs==0
            break
        b.append(rhs/(k*(k-r)))
    return b

def growing(m,n,r):
    # x^(r/2) g_r = (1-x)^(m+1/2)(1+x)^(n+1/2+2j) P(4x/(1+x)^2)
    j=(r-1-m-n)//2
    a,b=-j,-n-j
    def binom(t,k):
        return Q((-1)**k*rising(-t,k),factorial(k))
    c=[Q(0)]*(r+1)
    for i in range(j+1):
        p=Q(4**i*rising(a,i)*rising(b,i),rising(1-r,i)*factorial(i))
        for k in range(r-i+1):
            for l in range(r-i-k+1):
                c[i+k+l]+=p*(-1)**k*binom(Q(2*m+1,2),k)*binom(Q(2*n+1,2)+2*j-2*i,l)
    return c

def main():
    total=zeros=pairings=0
    for n in range(7):
        for m in range(n+1):
            M,d=m+n,n-m
            K=M+7
            V=potential(m,n,K)
            waves={}
            for r in range(1,K+1):
                F,h=evolve(V,r)
                assert not any(h[:r]) and h[r]==predicted(m,n,r)
                assert not any(h[r+1::2])
                invisible=r>d and (r-d)%2==1
                assert (not any(h))==invisible
                total+=1
                if invisible:
                    zeros+=1
                    waves[r]=F
            for r in range(M+1,K+1,2):
                c=growing(m,n,r)
                assert c[:r]==scalar(V,r),(m,n,r,c,scalar(V,r))
                C=sum(c[k]*c[r-k] for k in range(r+1))
                assert C==0
                for q,F in waves.items():
                    # constant term of (2/pi) integral Z_r partial_t F
                    out=0
                    for k,row in enumerate(F[:r+1]):
                        for i in range(r-k+1):
                            j=r-k-i
                            p=abs(i-j)
                            out+=2*p*c[i]*c[j]*row.get(p,0)
                    assert out==(r*C if r==q else 0),(m,n,r,q,out,r*C)
                    pairings+=1
    print(f'28 spin pairs, {total} waves, {zeros} invisible, {pairings} flux pairings passed.')
if __name__=='__main__':
    main()
