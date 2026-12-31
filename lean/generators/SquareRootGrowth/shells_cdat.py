import sys,pickle
from shells_fem import *
from fractions import Fraction as Fr
from math import lcm,gcd
from flint import fmpz_poly as ZP
U=6561
from flint import fmpq_poly as QP, fmpq
def jac(I):
    # c_k J_k^{(6,6)}(2x-1), c_k rounded to an integer multiple 1/64; exact rational monomial coefs
    y=QP([-1,2]);J=[QP([1]),7*y]
    for n in range(2,I):
        a=6;c=2*n+2*a
        # 2n(n+2a)(c-2) P_n=(c-1)c(c-2) y P_{n-1} -2(n+a-1)^2 c P_{n-2}
        J.append((J[-1]*y*((c-1)*c*(c-2))-J[-2]*(2*(n+a-1)**2*c))/(2*n*(n+2*a)*(c-2)))
    return J
def solve_(N,ZK,p,Nc=None):
    return fem(N,[a/U for a in ZK],p,full=True,Nc=Nc)
def rnd(sol,N,ZK,p,b,Nc=None):
    """b: bits per cell or common; scale 2^b relative to sup |V|"""
    r,V,maps=sol
    V=V/np.abs(V).max();I=p-5
    J=jac(I);cc=[Fr(4.**3*np.sqrt(k+1.)) for k in range(I)]
    JM=[[Fr(int(q.p),int(q.q))*cc[k] for q in J[k].coeffs()]+[Fr(0)]*(I-1-k) for k in range(I)]
    H=[[1,0,0,-10,15,-6],[0,1,0,-6,8,-3],[0,0,1,-3,3,-1],[0,0,0,10,-15,6],[0,0,0,-4,7,-3],[0,0,0,1,-2,1]]
    B=2**b;tab=[]
    for c in range(len(ZK)-1):
        h=ZK[c+1]-ZK[c];cell=[]
        for n in range(N if Nc is None else Nc[c]):
            loc=[Fr(float(V[i,n])) if i>=0 else Fr(0) for i in maps[c]]
            R=lambda q:int(round(q*B))
            gl=gcd(h,ZK[c]-ZK[c-1]) if c else h;gr=gcd(h,ZK[c+2]-ZK[c+1]) if c+2<len(ZK) else h
            d=[R(loc[0]),h//gl*R(loc[1]*gl/U),(h//gl)**2*R(loc[2]*gl**2/U/U/2),R(loc[3]),h//gr*R(loc[4]*gr/U),(h//gr)**2*R(loc[5]*gr**2/U/U/2)]
            pol=[sum(d[i]*H[i][j] for i in range(6)) for j in range(6)]+[0]*(p-5)
            rr=[R(sum(loc[6+k]*JM[k][j] for k in range(j,I))) for j in range(I)]
            q=[0]*(p+1)
            for j,a in enumerate(rr):
                q[j+3]+=a;q[j+4]-=3*a;q[j+5]+=3*a;q[j+6]-=a
            cell.append([x+y for x,y in zip(pol,q)])
        tab.append(cell)
    return tab
def gen(N,ZK,p,b,Nc=None):
    s=solve_(N,ZK,p,Nc);return s[0],rnd(s,N,ZK,p,b,Nc)
def check(ZK,tab):
    mass=cost=Fr(0);out=[]
    for c,cell in enumerate(tab):
        a=ZK[c];h=ZK[c+1]-a;Z=ZP([a,h]);u=[ZP(q) for q in cell]
        cos=lambda L:[(L[j-1] if j else -L[0])+(L[j+1] if j+1<len(L) else 0) for j in range(len(L)+1)]
        sin=lambda L:[(L[j+1] if j+1<len(L) else 0)-(L[j-1] if j else -L[0]) for j in range(len(L)+1)]
        def hh(L):
            C=cos(L);return [(U*U+Z*Z)*(L[j] if j<len(L) else 0)-U*Z*C[j] for j in range(len(C))]
        f=hh(hh(u));C=cos(f)
        w=[2*U*Z*(f[j] if j<len(f) else 0)+(U*U+Z*Z)*C[j]+(4*U**3*Z**3*u[j] if j<len(u) else 0) for j in range(len(C))]
        S=sin(w)
        g=[h*(U*U-Z*Z)*S[j]-(8*U*U*(2*j+1)*Z*Z*(3*h*f[j]+Z*f[j].derivative()) if j<len(f) else 0) for j in range(len(S))]
        m=Z**5*sum((q*q for q in f),ZP([0]));k=Z*sum((q*q for q in g),ZP([0]))
        I=lambda q:sum(Fr(int(x),i+1) for i,x in enumerate(q.coeffs()))
        mm=h*I(m);kk=I(k)/(64*U**4*h);mass+=mm;cost+=kk;out.append((mm,kk))
    return 2*float(cost/mass)**.5,out
if __name__=="__main__":
    ZK=[11,16,21,23,26,28,32,37,43,49,57,68,85,114,171,341,512,1024,2048,4096]
    for N,p in ((72,14),):
        for b in (60,50,45,40,36,32):
            r,tab=gen(N,ZK,p,b);q,_=check(ZK,tab)
            print(N,p,b,r,q,'chars',sum(len(str(x))+1 for c in tab for l in c for x in l),flush=True)
