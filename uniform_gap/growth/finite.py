"""Floating controls on actual finite grids. Inputs in twice-spin units."""
import numpy as np
import scipy.sparse as sp
import scipy.linalg as la
from scipy.special import gammaln


def block(J,outer):
    """Return 2 D Z D /(J sqrt(B)) as a sparse matrix. All inputs doubled."""
    a,b=(outer[0]+outer[1]+2)/2,(outer[2]+outer[3]+2)/2
    m,n=abs(outer[0]-outer[1])/2,abs(outer[2]-outer[3])/2
    J=J/2
    B=sorted(outer)[1]/2
    assert m%1==0 and (J-n)%1==0
    def sites(e):
        # Keep only the triangle, order by u, then d.
        I,H=np.indices((int(a+b-J)//2+2,int(J-e/2)+1),dtype=np.int32)
        l=I+H+e
        k=J+I-H
        use=(l>=m)&(l<a)&(k>=n)&(k<b)
        l,k=l[use],k[use]
        u,d=l+k,l-k
        def gamma(t):
            return gammaln(t+1)-gammaln(t+0.5)
        exponent=sum(gamma(t/2) for t in (u-J,u+J+1,J+d,J-d))
        return l,k,2*np.exp(0.5*exponent),I[use],H[use]
    l,k,D,i,h=sites(0)
    _,_,E,r,s=sites(1)
    ids=np.full((int(max(i.max(),r.max()))+2,int(max(h.max(),s.max()))+2),
                -1,dtype=np.int32)
    ids[r,s]=np.arange(len(r))
    rows=[]; cols=[]; data=[]
    for col,L,t,z,sign in [(ids[i,h],l+1,a,m,1),(ids[i-1,h-1],l,a,m,1),
                           (ids[i-1,h],k,b,n,-1),(ids[i,h-1],k+1,b,n,-1)]:
        at=np.flatnonzero(col>=0)
        X=L[at].astype(float)**2
        v=sign*np.sqrt((t*t-X)*(X-z*z)/(4*X-1))
        rows.append(at); cols.append(col[at])
        data.append(v*D[at]*E[col[at]]*2/(J*np.sqrt(B)))
    return sp.csr_matrix((np.concatenate(data),(np.concatenate(rows),np.concatenate(cols))),
                         shape=(len(D),len(E)))


def estimate(k,a):
    j=a-1
    A=block(2*k-1,[j,j,j-1,j])
    # Injective block by the triangular minor of the paper.
    co=sp.tril(A.T@A,format="coo")
    width=max(co.row-co.col)
    assert width<=k+1
    gram=np.zeros((width+1,A.shape[1]),order="F")
    gram[co.row-co.col,co.col]=co.data
    del co
    chol=la.cholesky_banded(gram,lower=True,overwrite_ab=True)
    g=np.random.default_rng(k).normal(size=A.shape[1])
    for _ in range(26):
        g=la.cho_solve_banded((chol,True),g)
        g/=la.norm(g)
    q=la.norm(A@g)
    defect=la.norm(A.T@(A@g)-q*q*g)/(q*q)
    if A.shape[1]<=800:
        assert abs(la.svdvals(A.toarray())[-1]-q)<1e-8
    centered=q*(k-.5)/k*np.sqrt(1-1/a)
    return A.shape[1],q,centered,defect


if __name__=="__main__":
    # A repeated pair, free first rows and mixed spectra, respectively.
    print("J  twice outer spins in pairing order   nullity  q/(J sqrt(B))")
    for j in (18,24,40):
        for J,offsets,m in [(2*j+1,[0,0,-3,2],0),(2*j,[0,0,0,0],0),
                             (2*j+1,[0,4,-2,-5],2),(2*j+1,[0,2,-4,1],1),
                             (2*j,[0,4,-2,8],2),(2*j,[0,4,-1,5],0)]:
            t=[j+d for d in offsets]
            J=2*round(np.sqrt(2*j))+J%2
            Z=block(J,t)
            sv=la.svdvals(Z.toarray())
            rank=sum(sv>=1e-8)
            assert Z.shape[1]-rank==m and rank and sv[rank-1]>1e-4
            print(f"{J/2:4.1f} {str(t):30s}{m:3d} {sv[rank-1]:12.7f}")
    print("\nHalf-step family with K^2=2a. Relative defect uses the normal equation.")
    print("       j      J  sources  q/(J sqrt(j))  q/a        defect")
    for k in (6,8,12,16,24,32,40,48,64,80,96):
        a=k*k//2
        size,q,centered,defect=estimate(k,a)
        print(f"{(a-1)/2:8.1f} {k-.5:6.1f} {size:8d} {q:12.8f} {centered:12.8f} {defect:.2e}",
              flush=True)
    print("\nNearby ratios. The centered column is q / (K sqrt(a/2)).")
    print("K    a  K^2/a      centered    defect")
    for k in (32,48):
        for target in (1,1.3,1.5,1.7,1.8,1.9,2,2.1,2.2,2.3,2.5,3,4):
            a=round(k*k/target)
            size,q,centered,defect=estimate(k,a)
            print(f"{k:2d} {a:4d} {k*k/a:.6f} {centered:12.8f} {defect:.2e}",flush=True)
