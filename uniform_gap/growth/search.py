"""Floating search on dyadic z cells. For the exact check use verify.py."""
from pathlib import Path
import numpy as np, scipy.linalg as la, scipy.sparse as sp
from scipy.interpolate import BarycentricInterpolator
def wave(c,N,L,M,ret=False):
    t=(1-np.cos(np.arange(L+1)*np.pi/L))/2
    u,w=np.polynomial.legendre.leggauss(L+9)
    u=(1+u)/2; w=w/2
    ip=BarycentricInterpolator(t,np.eye(L+1),rng=7)
    P=ip(u); Px=ip.derivative(u)
    n=N+4
    I=np.eye(n)
    X=np.eye(n,k=1)+np.eye(n,k=-1); X[0,0]=-1.
    Y=np.eye(n,k=1)-np.eye(n,k=-1); Y[0,0]=1.
    def block(k):
        lo=0 if k>M else 2.**-k
        width=2.**-min(M,k)
        z=lo+u*width
        X0=X[None,:,:]; Id=I[None,:,:]
        Z=z[:,None,None]
        h=(1+Z**2)*Id-Z*X0
        dh=2*Z*Id-X0
        E=(h@h)[:,:,:N]
        E1=(2*(h@dh))[:,:,:N]
        D=(np.arange(n)+.5)[None,:,None]
        V=(1/Z-Z)/8*Y@((c**2*Id+c**4*(Z+1/Z)/4*X0)@E+4*Z**2*Id[:,:,:N])
        W=np.sqrt(width*w/z)[:,None,None]*Z**3/(lo+width)**3
        Fi=W*E
        Ai=W*(V-2*D*(3*E+Z*E1))
        Bi=W*(-2*Z*D*E/width)
        def gram(A,B,T,U):
            return (((T[:,:,None]*U[:,None,:]).reshape(len(z),-1).T@
                  (A.transpose(0,2,1)@B).reshape(len(z),-1)).reshape(L+1,L+1,N,N)
                  .transpose(0,2,1,3).reshape((L+1)*N,-1))
        G=gram(Ai,Bi,P,Px)
        A=gram(Ai,Ai,P,P)+G+G.T+gram(Bi,Bi,Px,Px)
        B=gram(Fi,Fi,P,P)
        scale=(t*width+lo)/(lo+width)
        scale[scale==0]=1.
        v=np.repeat(scale**-3,N)
        return A*v[:,None]*v[None,:],B*v[:,None]*v[None,:]
    n0=(M+1)*L*N
    A=np.zeros(((L+1)*N,n0))
    B=np.zeros_like(A)
    for idx,k in enumerate(range(M+1,0,-1)):
        aa,bb=block(k)
        a0=idx*L*N
        for h in range(len(aa)):
            ll=min(len(aa)-h,n0-a0-h)
            if ll>0:
                A[h,a0:a0+ll]+=aa.diagonal(h)[:ll]
                B[h,a0:a0+ll]+=bb.diagonal(h)[:ll]
    b0=sp.spdiags(B,-np.arange(len(B)),n0,n0,format='csr')
    b0=b0+b0.T-sp.diags(B[0])
    chol=la.cholesky_banded(A,lower=True)
    v=np.random.default_rng(23).normal(size=n0)
    for _ in range(48):
        w=la.cho_solve_banded((chol,True),b0@v)
        lam=w@v/(v@v)
        v=w/la.norm(w)
    val=lam**-.5*2*np.sqrt(2)/c
    if ret:
        vp=np.vstack((v.reshape(-1,N),np.zeros((1,N))))
        out=[]
        for idx,k in enumerate(range(M+1,0,-1)):
            lo=0 if k>M else 2.**-k
            width=2.**-min(M,k)
            scale=(t*width+lo)/(lo+width)
            scale[scale==0]=1.
            coef=vp[idx*L:idx*L+L+1,:]/scale[:,None]**3
            out.append(np.polynomial.chebyshev.chebfit(t*2-1,coef,L))
        return val,np.array(out)
    return float(val)

def propose(N,L,M,path):
    val,coef=wave(2**.5,N,L,M,True)
    print(N,L,M,float(val))
    scale=2**52
    rows=[f"{N} {L} {M}"]
    right=[0]*N
    for j in range(M,-1,-1):
        v=[[int(np.rint(scale*x)) for x in row] for row in coef[j]]
        for i in range(N):
            v[0][i]=right[i]-sum(row[i] for row in v[1:])
            left=sum((-1)**r*row[i] for r,row in enumerate(v))
            assert left%2==0
            if j>=1:
                delta=(left%16)//2
                v[1][i]+=delta
                v[0][i]-=delta
                left-=2*delta
            right[i]=left//8 if j>=1 else left
        rows.extend(" ".join(map(str,row)) for row in v)
    path.write_text("\n".join(rows)+"\n",encoding="ascii")

if __name__=="__main__":
    out=Path("build")
    out.mkdir(exist_ok=True)
    propose(64,36,10,out/"proposal.txt")
