import numpy as np, scipy.linalg as sl, time, sys
from numpy.polynomial import polynomial as P, legendre as Lg
from shells_spl import cosm,sinm
from scipy.special import eval_jacobi
def locbasis(p,x,h):
    """quintic Hermite (value,d,dd at 0 and 1 in the global variable z; h cell length) and x^3(1-x)^3 J_k ; values, derivs d/dx"""
    M=np.array([[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,2,0,0,0],[1]*6,[0,1,2,3,4,5],[0,0,2,6,12,20]],float)
    C=np.linalg.inv(M).T   # rows: coefs of basis fn with unit datum
    sc=[1,h,h*h]*2
    V=[];D=[]
    for i in range(6):
        V.append(sc[i]*P.polyval(x,C[i]));D.append(sc[i]*P.polyval(x,P.polyder(C[i])))
    y=2*x-1
    for k in range(p-5):
        J=eval_jacobi(k,6,6,y);dJ=(k+13)/2*eval_jacobi(k-1,7,7,y)*2 if k else 0*x
        b=(x*(1-x))**3;db=3*(x*(1-x))**2*(1-2*x)
        c=4.**3*np.sqrt(k+1.)
        V.append(c*b*J);D.append(c*(db*J+b*dJ))
    return np.array(V),np.array(D)
def element(N,a,b,p,zp=3):
    h=b-a;x,w=Lg.leggauss(p+8);x=(x+1)/2;z=a+h*x;wq=w/2*h/z
    V,D=locbasis(p,x,h);L=len(V);G=np.zeros((N*L,)*2);Ma=G.copy()
    for q in range(len(x)):
        zz=z[q];M=np.eye(N);dM=np.zeros((N,N));m=N
        for _ in range(2):
            Hh=(1+zz*zz)*np.eye(m+1,m)-zz*cosm(m);dH=2*zz*np.eye(m+1,m)-cosm(m)
            dM=dH@M+Hh@dM;M=Hh@M;m+=1
        Dt=np.eye(m+2,m)*(2*np.arange(m)+1.)
        g=2*zz*np.eye(m+1,m)+(1+zz*zz)*cosm(m)
        Pt=(1-zz*zz)/(8*zz*zz)*sinm(m+1)@(g@M+4*zz**3*np.eye(m+1,N))
        v=zz**zp*V[:,q];dv=zp*zz**(zp-1)*V[:,q]+zz**zp*D[:,q]/h
        A=np.kron(v,Pt-zz*Dt@dM)+np.kron(dv,-zz*Dt@M);F=np.kron(v,M)
        G+=wq[q]*A.T@A;Ma+=wq[q]*F.T@F
    return G,Ma
def fem(N,kn,p,it=25,full=False,Nc=None):
    """unknowns order (basis, mode); nodal: knot0 none, last knot: no value; interior 3"""
    nc=len(kn)-1;I=p-5
    # global index of local basis
    pos=0;maps=[];prev=[-1]*3
    for c in range(nc):
        inter=list(range(pos,pos+I));pos+=I
        if c<nc-1: nx=[pos,pos+1,pos+2];pos+=3
        else: nx=[-1,pos,pos+1];pos+=2
        maps.append(prev+nx+inter);prev=nx
    n=pos*N;bw=0
    for m in maps:
        g=[i for i in m if i>=0];bw=max(bw,(max(g)-min(g)+1)*N)
    GB=np.zeros((bw,n),order='F');els=[]
    dg=np.zeros(n);dm=np.zeros(n)
    for c in range(nc):
        G,M=element(N,kn[c],kn[c+1],p)
        ok=[l for l,i in enumerate(maps[c]) if i>=0]
        li=np.concatenate([np.arange(N)+l*N for l in ok]);gi=np.concatenate([np.arange(N)+maps[c][l]*N for l in ok])
        o=np.argsort(gi);li=li[o];gi=gi[o]
        G=G[np.ix_(li,li)];M=M[np.ix_(li,li)];els.append((gi,G,M));dg[gi]+=np.diag(G)
    msk=np.ones(n,bool)
    if Nc is not None:
        for c in range(nc):
            for i in maps[c]:
                if i>=0: msk[i*N+Nc[c]:(i+1)*N]=False
    dg[~msk]=1
    d=1/np.sqrt(dg)*msk
    for gi,G,M in els:
        G*=d[gi][:,None]*d[gi];M*=d[gi][:,None]*d[gi]
        for j in range(len(gi)):
            GB[gi[j:]-gi[j],gi[j]]+=G[j:,j]
    GB[0,~msk]=1
    cb=sl.cholesky_banded(GB+0,lower=True,overwrite_ab=False) 
    X=np.random.default_rng(0).normal(size=(n,4))*msk[:,None]
    def mul(k,X):
        Y=np.zeros_like(X)
        for e in els: Y[e[0]]+=e[k]@X[e[0]]
        return Y
    for i in range(it):
        X=sl.cho_solve_banded((cb,True),mul(2,X))
        X,_=np.linalg.qr(X)
        e,U=sl.eigh(X.T@mul(1,X),X.T@mul(2,X));X=X@U
    r=2*np.sqrt(e[:2])
    return (r,(X[:,0]*d).reshape(pos,N),maps) if full else (r,int(msk.sum()))
if __name__=="__main__":
    dy=lambda l:[2.**-i for i in range(l,-1,-1)]
    for N,l,p in ((32,5,8),(64,6,10),(64,6,16),(64,6,24),(64,7,16),(64,7,24),(64,8,24),(80,7,24)):
        t0=time.time()
        try: print(N,l,p,*fem(N,dy(l),p),round(time.time()-t0,1),flush=True)
        except Exception as ex: print(N,l,p,ex,flush=True)
