# exact mirror of BoundedLegsCode.blkCheck
import itertools, collections, pickle
from math import isqrt
T2=1048576
def sq(v):
    x=1<<((v.bit_length()-1 if v else 0)//2+1)
    for _ in range(5):
        x=(x+(v//x if x else 0))>>1
    return x
sub=lambda a,b:max(a-b,0)
def site(a,c,U,V,S,m,n):
    return m<=a and n<=c and 32+n<=U+m and 32<=V+m+n and U+m<=S+32+n and U<=S+V+n
def FX(S0,S1,i,j): return sub(S1+1,i)*(S0+j+1)
def FD(c,S0,S1,n,i,j): return sub(S1,i)*(S0+j+1)*sub(S0+j+sub(c,n)+1,i)*sub(S1+j,i+n)
def ND(S0,S1,i,j): return sub(S0+j+1,i)*sub(S1+j,i+1)
def enc(t,e,L,D,H,Dp): return sub(t,e)**2*D<=L and H<=(t+e)**2*Dp
def links(a,b,c,U,V,W,S0,S1):
    N=W*(c+1); tX={};tD={};X=[];Dl=[]
    for k in range(N):
        m,n=k%W,k//W
        i=sub(U+m,32+n);j=sub(V+m+n,32)
        s=site(a,c,U,V,S0,m,n)
        if s!=site(a,c,U,V,S1,m,n): return None
        CX=T2*(sub(a,m)+1)*(b+m+1)*m*(m+b-a)*i*j
        d=2*S0*S1*((b-a+2*m)**2-1)
        x=sq(CX*(FX(S0,S1,i,j)+FX(S1,S0,i,j))//d) if d>0 else sq(0)
        CD=T2*(sub(c,n)+1)*n*(i+1)*j
        d=S0*S1*ND(S0,S1,i,j)
        y=sq(CD*FD(c,S0,S1,n,i,j)//d) if d else sq(0)
        if not s: x=y=0
        tX[k]=x;tD[k]=y
        if s and m>=1 and site(a,c,U,V,S0,m-1,n):
            D=S0*S1*((b-a+2*m)**2-1); X.append((x,CX*FX(S1,S0,i,j),D,CX*FX(S0,S1,i,j),D))
        elif x: return None
        if s and n>=1 and site(a,c,U,V,S0,m,n-1):
            D=S0*S1; Dl.append((y,CD*FD(c,S1,S0,n,i,j),D*ND(S1,S0,i,j),CD*FD(c,S0,S1,n,i,j),D*ND(S0,S1,i,j)))
        elif y: return None
    e=1
    while not all(enc(t,e,*r) for t,*r in X+Dl):
        e+=1
        if e>400: return None
    return N,tX,tD,e
def psd(K,rows):
    rows=[r[:] for r in rows]
    for k in range(K):
        d,rs=rows[k][0],rows[k][1:]
        if d<1: return False
        w=len(rs)
        for s in range(w):
            if k+1+s>=K: break
            for t in range(s,w):
                p=rs[s]*rs[t]; q=abs(p)//d; q=q if p>=0 else -q
                rows[k+1+s][t-s]-=q
            rows[k+1+s][0]-=w
    return True
def check(a,b,c,U,V,W,S0,S1,tau,L=None):
    L=L or links(a,b,c,U,V,W,S0,S1)
    if L is None: return 0
    N,tX,tD,e=L
    X=lambda k:tX.get(k,0); D=lambda k:tD.get(k,0)
    q=(2333696//(1000*S0)+1+4*e)**2; K=(N+1)//2; rows=[]
    for r in range(K):
        p=2*r+tau
        dd=X(p)**2+X(p+1)**2+D(p)**2+D(p+W)**2-q if site(a,c,U,V,S0,p%W,p//W) else 1048576
        E=X(p+1)*X(p+2);f=(X(p)*D(p+W-1) if p+W>0 else 0)+D(p+W)*X(p+W);g=X(p+1)*D(p+W+1)+D(p+W)*X(p+W+1);h=D(p+W)*D(p+2*W)
        rows.append({3:[dd,E+f,g,h],5:[dd,E,f,g,0,h],7:[dd,E,0,f,g,0,0,h]}[W])
    return e if psd(K,rows) else 0
def params(t,M):
    a,b,c=t; I=(b-a+M+c)//2; J=(b-a-M-c)//2
    return a,b,c,I+32,J+32,(a+1 if a%2==0 else a+2)
def perms(t0):
    a,b,c=t0; return [(a,b,c),(a,c,b),(b,c,a)]
if __name__=="__main__":
    plan={};tot=0;hist=collections.Counter();mxe=0;bad=[]
    for t0 in itertools.combinations_with_replacement(range(2,7),3):
        for M in range(-sum(t0),sum(t0)+1,2):
            S=max(3,M+2); chain=[]
            while S<=226:
                best=None
                for pi,t in enumerate(perms(t0)):
                    P=params(t,M)
                    for tau in (0,1):
                        ck=lambda s:check(*P,S,s,tau)
                        e=ck(S)
                        if not e: continue
                        e2=ck(226)
                        if e2: lo=226;e=e2
                        else:
                            lo,hi=S,226
                            while hi-lo>1:
                                m=(lo+hi)//2; x=ck(m)
                                if x: lo=m;e=x
                                else: hi=m
                        size=P[5]*(t[2]+1)*P[5]
                        key=(-lo,size)
                        if best is None or key<best[0]: best=(key,(pi,tau,lo,e))
                if best is None: bad.append((t0,M,S)); break
                chain.append(best[1]); S=best[1][2]+1; mxe=max(mxe,best[1][3])
            plan[(t0,M)]=chain; tot+=len(chain); hist[len(chain)]+=1
    print(tot,sorted(hist.items()),mxe,len(bad),bad[:20])
    pickle.dump(plan,open("plan2.pkl","wb"))
