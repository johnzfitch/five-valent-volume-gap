"""Certificate for Theorem 1.2 of "Logarithms at the Physical Boundary", for the pair (n, n).
Written by OpenAI Codex. Python 3 and python-flint 0.9.0.
Run without -O: python jets.py n N, with (n, N) = (3, 435), (4, 700), (5, 1050).
Each run bounds the infinite-dimensional remainder as in Section 4 of the paper.
"""
from flint import arb_mat, arb as R, arb_series as S,ctx
from math import comb, factorial
import sys
if not __debug__: raise RuntimeError("Enable assertions")
n,N=map(int,sys.argv[1:3])
ctx.cap=n+1
ctx.prec=10*N+250
assert 1 <= n <= 12 and N >= 8*n*n
nu=R(n)-R(1)/2
A=nu*(nu+1)
# Bound on k times the absolute kth coefficient of p.
L=1
ak=R(1)
for k in range(1,n+1):
    ak=ak*(k-1-nu)*(k+nu)/k**2
    L=max(L,int(float(abs(ak)*k))+2)
    assert abs(ak)*k<L
def seeds(b):
    B=int(float(b[0]))
    assert b[0]>=B and B>=4
    K=24*B
    a=1/b
    s=t=S([0])
    for k in range(K):
        s=s+a
        t=t+k*a
        a=a*((k-nu)*(k+nu+1)*(2*k+1))/(2*(k+1)**2*(b+k+1))
    # Cauchy on |epsilon|=1/2. Bound k times the absolute p
    # coefficient by L and reduce real b to B-1.
    err=L*R(factorial(K))*R(factorial(B-3))/R(factorial(B+K-2))
    e=S([R(0,err*2**i) for i in range(n+1)])
    return s+e,t+e

def moments():
    table={}
    for offset in (0,1):
        b2=4*N+10+offset
        b=S([R(b2)/2,R(1)/2])
        s,t=seeds(b)
        while b2>=2:
            if b2<=N+1:table[b2]=t
            if b2<=3:break
            u=((R(1)/2-A)*t-A*s/2)/(b-R(3)/2)
            s,t=((b*s+t)/(b-1)),((b*t+u)/(b-1))
            b2-=2
            b=b-1
    # u = sum k^2 a(k,b)
    return table

def coeffs():
    L=[[] for l in range(N+1)]
    # need b up to N/2+.5
    tab=moments()
    ev={}
    for b2 in range(3,N+2):
        b=S([R(b2)/2,R(1)/2])
        ev[b2]=-A*b.gamma()*(b-1).gamma()*(b+1+nu).rgamma()*(b-nu).rgamma()
    for j in range(1,N+1):
        new={}
        for b2,a in tab.items():
            l=b2-j-1
            if l<0: continue
            L[l].append([a[i]*(-1)**j/j for i in range(n)])
            if b2+2 in tab:
                b=S([R(b2)/2,R(1)/2])
                new[b2+2]=(b*a+(R(j)/2-b-1)*tab[b2+2])*2/j
        tab,ev=ev,new
    return L

def frob():
    L=coeffs()
    out=[[[R(0) for j in range(n)] for i in range(n)] for l in range(N+1)]
    for l in range(N+1):
        p=S([R(l+1)/2,R(1)/2])
        v=p.gamma()**2*(p-nu).rgamma()*(p+nu+1).rgamma()/2
        d=int(l%2==0 and l<2*n)
        # log^j/j! basis
        for i in range(n):
            a=out[l][i]
            if d:
                assert a[-1]==0
            for j in range(n-1-d,-1,-1):
                a[j+d]=(a[j]-sum(v[k-j]*a[k] for k in range(j+d+1,n)))/v[d]
            if d:a[0]=R(int(i==l//2))
        for j,c in enumerate(L[l]):
            for i in range(n):
                a=out[l][i]; h=out[l+1+j][i]
                for k in range(n-i):
                    h[k]-=sum(c[r-k]*a[r] for r in range(k,n-i))
    return out

def euler(out):
    # y=x/(1+x); keep powers of log(x). Binomial transform by additions.
    for i in range(n):
        for j in range(n-i):
            for start in range(N,1,-1):
                for k in range(start,N+1):
                    out[k][i][j]+=out[k-1][i][j]
    return out

def values(E,x,i):
    z=x/(1+x)
    u=x.log()
    f=0
    for row in reversed(E):
        f=f*z+sum(row[i][j]*u**j/factorial(j) for j in range(n-i))
    return f

def check():
    print('n =',n,'degree =',N,'precision =',ctx.prec,'L =',L,flush=True)
    E=euler(frob())
    ctx.prec=400
    radius=R(2)/3
    M=sum(sum(sum(abs(c) for c in a) for a in row)*radius**k for k,row in enumerate(E))
    C=1000*(100*(n+1)**2)**n
    delta=C*M*100*(n+1)**2*(N+2)*(R(76)/100)**N
    print("M",M.str(7),"residual",delta.str(7),flush=True)
    eps=[500*L*delta*(512*L)**k for k in range(n)]
    X=S([1,1])
    jets=[values(E,X,i) for i in range(n)]
    J=arb_mat([[jets[i][j]+R(0,eps[j]) for j in range(n)] for i in range(n)])
    d=J.det()
    print("last jet error bound",eps[-1].str(7),"det",d.str(16),flush=True)
    cases={
      3:([1,-2183,8381173],[1,3,21,59,99]),
      4:([100000,-327280597,10004745900000,-409560906000000000],[1,7,11,24,41,71,99]),
      5:([10000000000000, -11262861460973897, 2075687499312833200000, -2472085245305008400000000000, 1609509229444014700000000000000000],
         [1,10,16,20,31,43,60,83,99])
    }
    if n in cases:
        a,nodes=cases[n]
        for k,num in enumerate(nodes):
            x=R(num)/100
            w=sum(v*values(E,x,i) for i,v in enumerate(a))
            w=(w+R(0,2*sum(map(abs,a))*delta))/a[0]
            print("x",num,"/100 witness",w.str(10),flush=True)
            assert (-1)**k*w>0
    assert d>0 or d<0
    print("PASS")
if __name__=='__main__':check()
