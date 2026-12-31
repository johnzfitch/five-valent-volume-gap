"""Floating explorations beyond the exact systems. No proof uses this file.

Work on nonnegative nodes of the common grid for m=1, A=r=B-1 even.
Construct the two orthogonal systems independently as Jacobi eigenvectors.
After multiplying values by sqrt(w*z), QR in the vertical basis gives
the parity space of traces and the unit degree-r target. The Gram matrix
in that space is assembled once per cutoff. Lower degrees for fixed
horizontal index give a partial sum of vertical spectral projections.
"""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
from scipy.linalg import eigh_tridiagonal, qr, solve, norm
from sys import argv


def chain(links, a):
    n = len(links)
    d, v = eigh_tridiagonal(np.zeros(n+1), links, lapack_driver="stevd")
    assert np.max(np.abs(d - np.arange(-n,n+1,2))) < 1e-7
    return np.ascontiguousarray(v[:a+1,n//2:n//2+a+1])


def evaluate(B):
    A = B-1
    assert A%2 == 0
    i = np.arange(1.,2*B+1)
    j = np.arange(1.,2*A+1)
    X = chain(np.sqrt(((2*B+2)**2-(i+1)**2)*((i+1)**2-1)/(4*(i+1)**2-1)), A)
    Y = chain(np.sqrt(j*(2*A+1-j)), A)
    # Node phases in the vertical basis are arbitrary, but consistent.
    # Horizontal phase must match its bottom row.
    X *= np.sign(X[0])
    Y[:,1:] *= np.sqrt(2.)
    x = np.arange(A+1.)
    T = Y[::2].T*np.sqrt((B+1.)**2-x[:,None]**2)/B
    Q, R = qr(T, mode="economic")
    charges = (np.arange(A+1.)+1)*(np.arange(A+1.)+2)
    X *= np.sqrt((2*B+1)/charges[:,None])
    f = np.zeros(Q.shape[1])
    f[-1] = 1

    def minimum(G):
        h = solve(G, f, assume_a="pos")
        assert norm(G@h-f) < 1e-7
        return h[-1]

    # The two single layers are sums of projected columns.
    first = (X*Y[::-1])@Q
    second = (X[:-2]*Y[-3::-1])@Q
    G = first.T@first
    a = minimum(G)
    b = minimum(G + second.T@second)
    # A separate node-space Gram matrix for the whole cutoff.
    accum = np.zeros((2,A+1,A+1))
    G = np.zeros_like(accum[0])
    tmp = np.empty_like(G)
    for j in range(A+1):
        np.multiply.outer(Y[j], Y[j], out=tmp)
        accum[j%2] += tmp
        np.multiply.outer(X[A-j], X[A-j], out=tmp)
        tmp *= accum[j%2]
        G += tmp
    c = minimum(Q.T@G@Q)
    assert a >= b >= c >= 1
    if B==161:
        assert np.allclose([a,b,c], [1.99028453,1.90716314,1.89583205], atol=2e-8,rtol=0)
    if B==321:
        assert np.allclose([a,b,c], [2.12717357,2.00420335,1.98154368], atol=2e-8,rtol=0)
    print(B, *("%.8f"%v for v in [a,b,c]), flush=True)


if __name__ == "__main__":
    print("Exploratory floating point. B E_1 E_2 E_all for A=r=B-1, m=1")
    for b in map(int, argv[1:] or [161,321,641,1281]):
        evaluate(b)
