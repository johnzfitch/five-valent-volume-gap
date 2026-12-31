"""Floating search only. The rational verifier reads the integer proposal independently."""
from pathlib import Path
import numpy as np
from scipy import sparse as sp
from scipy.sparse.linalg import splu
from scipy.interpolate import BarycentricInterpolator


def elements(n, degree, edges):
    # Nodal values of x**3 P in one cell. Coefficients of P are polynomial.
    L = degree
    t = (1-np.cos(np.arange(L+1)*np.pi/L))/2
    u, wg = np.polynomial.legendre.leggauss(L+9)
    u = (u+1)/2
    wg = wg/2
    pol = BarycentricInterpolator(t, np.eye(L+1), rng=5)
    B, Bp = pol(u), pol.derivative(u)
    m = n+4
    C = np.eye(m,k=1)+np.eye(m,k=-1)
    C[0,0] = -1.
    S = np.eye(m,k=1)-np.eye(m,k=-1)
    S[0,0] = 1.
    eye = np.eye(m)
    D = 2*np.arange(m)+1
    for left,right in zip(edges,edges[1:]):
        h = right-left
        z = (left+h*u)[:,None,None]
        H = (1+z*z)*eye-z*C
        E = (H@H)[:,:,:n]
        Ez = (2*H@(2*z*eye-C))[:,:,:n]
        V = ((1-z*z)/(8*z*z))*(S@(2*z*E+(1+z*z)*(C@E)+4*z**3*eye[:,:n]))
        W = np.sqrt(h*wg[:,None,None]/z)*(z/right)**3
        F = W*E
        A = W*(V-D[None,:,None]*(3*E+z*Ez))
        R = -W*D[None,:,None]*E*z/h
        X = (left+t*h)/right
        phi = B*X**-3
        dphi = Bp*X**-3
        i,j = np.nonzero(np.abs(np.subtract.outer(np.arange(n),np.arange(n)))<=8)

        def gram(P,Q,V,W):
            prod = (P.transpose(0,2,1)@Q)[:,i,j]
            return (prod.T@(V[:,:,None]*W[:,None,:]).reshape(len(u),-1)).reshape(-1,L+1,L+1)

        ar = gram(A,R,phi,dphi)
        cost = gram(A,A,phi,phi) + ar
        # Reverse the two angular indices, then the radial indices.
        perm = np.lexsort((i,j))
        cost += ar[perm].transpose(0,2,1)
        cost += gram(R,R,dphi,dphi)
        mass = gram(F,F,phi,phi)
        yield i,j,cost,mass


def propose(n=64,L=7,step=6,stop=200,save=False):
    den = [1, 1.0625, 1.25, 1.5, 2, 3, 4, 6]
    den += list(range(8,stop+1,step))
    edges = 1/np.array(den[::-1])
    cells = len(edges)-1
    # Impose zero at both ends and assemble the sparse normal equations.
    size = (cells*L-1)*n
    rr,cc,costs,masses = [],[],[],[]
    for k,(i,j,cost,mass) in enumerate(elements(n,L,edges)):
        idx = (k*L+np.arange(L+1)-1)*n
        r = i[:,None,None]+idx[None,:,None]
        c = j[:,None,None]+idx[None,None,:]
        good = (r>=0)&(r<size)&(c>=0)&(c<size)
        rr.append(np.broadcast_to(r,good.shape)[good].astype(np.int32))
        cc.append(np.broadcast_to(c,good.shape)[good].astype(np.int32))
        costs.append(cost[good])
        masses.append(mass[good])
    def make(vals):
        mat = sp.coo_matrix((np.concatenate(vals),ij),shape=(size,size)).tocsc()
        mat.eliminate_zeros()
        return (mat+mat.T)*0.5
    ij = np.concatenate(rr),np.concatenate(cc)
    del rr,cc
    A = make(costs)
    B = make(masses)
    del costs,masses,ij
    factor = splu(A,permc_spec="MMD_AT_PLUS_A",diag_pivot_thresh=0,
                  options={"SymmetricMode":True})
    v = np.random.default_rng(71).normal(size=size)
    for _ in range(18):
        v = factor.solve(B@v)
        v /= np.linalg.norm(v)
    print(n,L,step,1/edges[0],size,factor.nnz,2*np.sqrt(v@(A@v)/(v@(B@v))),flush=True)
    if save:
        v = np.vstack((np.zeros(n),v.reshape(-1,n),np.zeros(n)))
        return edges,v

def encode(n,degree,step,stop,path):
    """Integer Chebyshev coefficients after removing the common factor x^3."""
    from fractions import Fraction
    edges,v = propose(n,degree,step,stop,True)
    t = (1-np.cos(np.arange(degree+1)*np.pi/degree))/2
    scale = 2**47
    out = [f"{n} {degree} {len(edges)-1}"]
    old = [0]*n
    for k,(left,right) in enumerate(zip(edges,edges[1:])):
        z = left+t*(right-left)
        p = scale*v[k*degree:k*degree+degree+1,:]/z[:,None]**3
        coef = np.polynomial.chebyshev.chebfit(t*2-1,p,degree)
        rows = [[2*int(np.rint(a)) for a in line] for line in coef]
        # Round the two endpoint values, then impose them exactly in T0 and T1.
        new = [2*int(np.rint(a)) for a in p[-1]]
        for i in range(n):
            lo = old[i]-sum((-1)**r*rows[r][i] for r in range(2,degree+1))
            hi = new[i]-sum(rows[r][i] for r in range(2,degree+1))
            rows[0][i],rows[1][i] = (hi+lo)//2,(hi-lo)//2
        old = new
        out.append(" ".join(str(Fraction(float(x)).limit_denominator(100000))
                            for x in (left,right)))
        out.extend(" ".join(map(str,row)) for row in rows)
    assert not any(old)
    path.write_text("\n".join(out)+"\n",encoding="ascii")


if __name__=="__main__":
    proposal = Path(__file__).with_name("build")
    proposal.mkdir(exist_ok=True)
    encode(224,8,6,1000,proposal/"proposal.txt")
