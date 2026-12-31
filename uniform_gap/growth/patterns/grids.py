"""Numerical controls on the original spin blocks from ../finite.py.

No extrapolations or numerical ranks enter a proof. All spin inputs doubled.
Run with one BLAS thread, numpy and scipy.
"""
from pathlib import Path
import sys

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from finite import block


def gap(J, ordered):
    """All the supplied pairings have injective source block."""
    outer = np.asarray(ordered)
    B = sorted(outer)[1] / 2
    M = block(J, outer)
    H = sp.tril(M.T @ M, format="coo")
    width = (H.row - H.col).max()
    band = np.zeros((width+1, M.shape[1]), order="F")
    band[H.row-H.col, H.col] = H.data
    del H
    L = la.cholesky_banded(band, lower=True, overwrite_ab=True)
    x = np.random.default_rng(71).normal(size=M.shape[1])
    from scipy.sparse.linalg import LinearOperator, eigsh
    inv = LinearOperator((len(x), len(x)),
                         lambda v: la.cho_solve_banded((L, True), v, check_finite=False),
                         dtype=float)
    _, vectors = eigsh(inv, k=1, which="LA", v0=x, ncv=12, tol=1e-12)
    x = vectors[:, 0]
    y = M @ x
    ratio = la.norm(y)
    error = la.norm(M.T @ y - ratio**2*x) / ratio**2
    if M.shape[1] < 450:
        assert abs(ratio-la.svdvals(M.toarray())[-1]) < 1e-8
    return ratio, ratio*J*np.sqrt(B)/(4*(2*B+1)), error, M.shape[1]


if __name__ == "__main__":
    print("Center. B=256. Fixed J closest to 2 sqrt(B) in its residue (rounding up).")
    print("pairs in doubled offsets from B   J    q/(J sqrt(B))  residual  sources")
    for off in ([0,0,-1,0],[0,0,-1,1],[0,0,-1,2],[0,0,-1,3],[1,1,-1,0]):
        J = 64+sum(off)%2
        q, _, err, size = gap(J, 512+np.array(off))
        print(f"{str(off):25s} {J/2:4.1f} {q:12.7f} {err:9.2e} {size:7d}",flush=True)

    print("\nLeft end. L=log((2B+1)/K^2). sigma=q/(2(2B+1)).")
    print("A = predicted limit of L sigma. C_est=L-A/sigma, compared to the second term.")
    print("These are finite grids only. K is modest, L finite, no error bound.")
    print("pairs by doubled offset  K     B       L  L sigma  A        C_est    C      residual")
    for off in ([0,0,-1,0], [0,0,0,1], [1,1,-1,0], [0,0,-2,1], [0,0,-3,0],
                [0,0,-1,2], [0,2,-3,4], [0,2,-1,4], [0,0,-1,1], [0,0,-1,3]):
        if sum(off)%2:
            exc, = [p for p in off if sum((p-u)%2 for u in off)==3]
            like = [u for u in off if u!=exc]
            shifts = [(sum(like)-2*u-exc-1)//2 for u in like]
            A = np.pi/(1+sum(k>=0 for k in shifts)%2)
            ds = [max(k,-1-k) for k in shifts]
            C = 5*np.log(2)-4+np.euler_gamma+sum(sum(1/i for i in range(1,d+1)) for d in ds)
        else:
            A = np.pi*(1+(off[-1]==3))
            C = np.nan
        for K0, scale in [(4,2),(8,25),(8,100),(8,400),(12,100)]:
            K = K0 if sum(off)%2 else K0+.5
            B2 = round(K*K*scale)-1
            L = np.log((B2+1)/K**2)
            q,sigma,err,size = gap(int(2*K-1), B2+np.array(off))
            print(f"{str(off):20s} {K:4.1f} {B2/2:7.1f} {L:6.3f} {L*sigma:7.4f} {A:7.4f} "
                  f"{L-A/sigma:8.4f} {C:7.4f} {err:.2e}", flush=True)
