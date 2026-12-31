"""Floating controls for Theorem 1.1, using finite.py from the preceding paper."""
from pathlib import Path
import runpy

import numpy as np
import scipy.linalg as la
from scipy.sparse import tril

block = runpy.run_path(str(Path(__file__).resolve().parents[1]/"finite.py"))["block"]


def levels(k, a, lam, max_level=3):
    """Return estimates for 2 singular values of DZD / a, with residuals."""
    assert k>0 and a>0 and lam%2
    j2 = a-1
    outer = [j2, j2, j2-(lam+1)//2, j2-(lam-1)//2]
    assert min(outer)>0
    A = block(2*k-1, outer)
    # block is in units J*sqrt(B). Switch to units of a.
    A *= ((k-.5)*np.sqrt(sorted(outer)[1]/2)/a)
    lower = tril(A.T@A, format="coo")
    width = max(lower.row-lower.col)
    assert width<=k+1
    band = np.zeros((width+1,A.shape[1]),order="F")
    band[lower.row-lower.col,lower.col] = lower.data
    del lower
    chol = la.cholesky_banded(band,lower=True,overwrite_ab=True)
    dim = min(A.shape[1],max_level+6)
    X = np.random.default_rng(311).standard_normal((A.shape[1],dim))
    for _ in range(38):
        X = la.qr(la.cho_solve_banded((chol,True),X),mode="economic")[0]
    _,s,V = la.svd(A@X, full_matrices=False)
    values = s[::-1][:max_level]
    vectors = X@V[::-1][:max_level].T
    rel = la.norm(A.T@(A@vectors)-vectors*values**2,axis=0)/values**2
    if A.shape[1]<800:
        assert np.allclose(values,la.svdvals(A.toarray())[::-1][:max_level],
                           atol=1e-9,rtol=1e-10)
    return A.shape[1],values,rel


if __name__=="__main__":
    print("K^2=2a. Positive levels divided by a. Relative residuals of the normal equation.")
    print("lambda    K   sources         q1/a         q2/a         q3/a      res1     res2     res3")
    for lam in (1,-1,3,-3,5,-5,7,-7):
        for k in (6,12,24,40,56):
            size,q,r = levels(k,k*k//2,lam)
            print(f"{lam:6d} {k:4d} {size:9d}",*(f"{x:12.8f}" for x in q),
                  *(f"{x:8.1e}" for x in r), flush=True)
