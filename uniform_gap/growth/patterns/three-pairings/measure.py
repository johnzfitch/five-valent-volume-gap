"""All three pair spins on the same low state, J=1 and equal outer spins.

Uses NumPy and SciPy, and grid.py from this folder. Coupling labels in this
file are ordinary spins. This computation has no role in the proof.
"""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[key]="1"
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import grid
import numpy as np
from scipy.linalg import eigh_tridiagonal


def cas(s):
    return s*(s+1)


def bc(a,b,c,g,l):
    """Jacobi matrix of (b+c)^2 in the ((a,b)l,c)g basis."""
    l = np.asarray(l,dtype=float)
    R = cas(l)
    diag = (cas(b)+cas(c)+(R+cas(b)-cas(a))*(cas(g)-R-cas(c)) /
            np.where(l==0,1,2*R))
    u = l[1:]**2
    off = np.sqrt((u-(a-b)**2)*((a+b+1)**2-u)*
                  (u-(c-g)**2)*((c+g+1)**2-u)/(4*u*(4*u-1)))
    return diag,off


def ground(B):
    """Positive eigenvector of 8T in the (23)(45) grid."""
    M = 2*B+1
    K = grid.block(2,2*B,(0,0,0,0))
    H = (K.T@K).tocsr()
    eig, vec = eigh_tridiagonal(H.diagonal(),H.diagonal(1),
                                select='i',select_range=(0,0))
    x=vec[:,0]
    v=K@x
    y=np.linalg.norm(v)
    assert abs(y*y-eig[0])<1e-6
    i,d = np.indices((M,3))
    d=d-1
    ok=(i>=d)&(i-d<M)&(2*i-d>=1)
    # Ordered first by l, then d, as in grid.block.
    l = i[ok]
    d = d[ok]
    psi = np.empty(len(l),complex)
    psi[d==0]=x
    psi[d!=0]=v/y
    # Real positive links to the coupled Condon--Shortley convention.
    return l,l-d,psi*(-1j)**d/np.sqrt(2),2*M*y


def recouple(B,l,c,psi):
    """Replace spin c of (45) by spin g of (234), retaining l."""
    phi = np.zeros_like(psi)
    gs = np.zeros_like(l)
    cut = np.r_[0,1+np.flatnonzero(np.diff(l)),len(l)]
    for i,j in zip(cut,cut[1:]):
        a = int(l[i])
        g = np.arange(max(abs(a-B),B-1),min(a+B,B+1)+1)
        d,e = bc(a,B,B,1,g)
        E,R = eigh_tridiagonal(d,e)
        # At the largest g the recoupling coefficient is positive.
        R *= np.sign(R[-1])
        h = np.argsort(c[i:j])
        assert max(abs(E-cas(c[i:j][h]))) < 1e-6
        phi[i:j] = R@psi[i:j][h]
        gs[i:j] = g
    assert abs(np.linalg.norm(phi)-1) < 1e-8
    return gs,phi


def moments(B):
    M = 2*B+1
    L = np.log(M)
    ls,c,psi,q = ground(B)
    gs,phi = recouple(B,ls,c,psi)
    X = np.log1p(ls)/L
    y = np.zeros_like(phi)
    z = np.zeros_like(phi)
    for g in range(B-1,B+2):
        ix = np.flatnonzero(gs==g)
        l = ls[ix].astype(float)
        d,e = bc(B,B,B,g,l)
        E,R = eigh_tridiagonal(d,e,lapack_driver="stevd")
        assert max(abs(E-cas(l)))<1e-5
        p = phi[ix]
        # (34) and (24) are interchanged by swapping the two equal spins
        # of (23), the diagonal sign (-1)^(2B-l).
        S = (-1.)**l
        W = np.log1p(l)/L
        y[ix]=R@(W*(R.T@p))
        z[ix]=S*(R@((np.log1p(2*B-l)/L)*(R.T@(S*p))))
    defect = abs(np.vdot(phi,X*phi)-np.vdot(phi,y))
    return (q,float(np.vdot(phi,X*phi).real),float(np.vdot(phi,z).real),
            np.linalg.norm(y-(1-X)*phi),
            np.linalg.norm(z-abs(2*X-1)*phi),defect)


if __name__=="__main__":
    print("J=1, four equal integer spins. Low positive eigenstate of 8T.")
    print("B    q             E(X)        E(Z)     ||X+Y-1||  ||Z-|2X-1|||  cyclic error")
    for B in (2,4,8,16,32,64,128,256,512,1024):
        q,x,z,ex,ez,cyc = moments(B)
        print(f"{B:4d} {q:11.6f}  {x:11.8f} {z:11.8f} {ex:11.8f} {ez:12.8f} {cyc:11.2e}",flush=True)
        assert cyc<1e-8
