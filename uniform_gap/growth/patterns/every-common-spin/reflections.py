"""Finite-section test of both reflection matrices of reflections.tex.
Run with Python, NumPy and SciPy. No repository modules or fitted phase.
The outgoing boundary at i=R is first-order accurate. This is a numerical
diagnostic only. Matrix entries refer to the conventions of the paper.
"""
import numpy as np
from scipy.special import loggamma
import scipy.sparse as sp
from scipy.sparse.linalg import splu


def reflection(J, r, p, m, n, k=None):
    def ratio(x, q):
        return np.exp(2j*loggamma(complex(x, q)).imag)

    def P(d):
        return ratio((1+d+r)/2, p/2)*ratio((1+d-r)/2, p/2)

    return -ratio(r, p)*ratio(1+r, p)/ratio(J+1, p)/(P(n-m)*P(n+m) if k is None else P(-k))


def measure(J, m, n, R, sigma, k=None, cap=None):
    right = k is not None
    # On the right use the actual two finite chains from i=R to their ends.
    # The second cutoff is cap-k, and the propagation variable is cap/i.
    extent = cap+int(abs(k))+2 if right else R

    def grid(eps):
        I, L = np.indices((extent+1, int(J-eps/2)+1))
        ok = (I+L+eps >= m) & (J+I-L >= n)
        if right:
            ok &= (I+L+eps < cap) & (J+I-L < cap-k) & (I >= R+1-eps)
        ix = np.full((extent+2, int(J)+2), -1)
        ix[I[ok], L[ok]] = np.arange(ok.sum())
        return I[ok], L[ok], ix

    # Assemble the links of the symmetric operator directly, without D weights.
    I, L, _ = grid(0)
    i, l, ix = grid(1)
    a, b = I+L, J+I-L
    rows, cols, data = [], [], []
    for col, s, t, d, sign in (
        (ix[I,L], a+1, b, m, 1),
        (ix[I-1,L-1], a, b, m, 1),
        (ix[I-1,L], b, a, n, -1),
        (ix[I,L-1], b+1, a, n, -1),
    ):
        ids = np.flatnonzero(col >= 0)
        x, y = s[ids].astype(float), t[ids].astype(float)
        w = (x*x-d*d)*(x*x-(J-y)**2)*((J+y+1)**2-x*x)/(4*x*x-1)
        if right:
            top = cap if sign == 1 else cap-k
            w *= ((top-x)*(top+x))/cap**2
        rows.append(ids)
        cols.append(col[ids])
        data.append(sign*np.sqrt(w))
    A = sp.csc_matrix((np.concatenate(data), (np.concatenate(rows),
                       np.concatenate(cols))), shape=(len(I), len(i)))
    C = np.zeros((int(J)+1, int(J+0.5)))
    for u in range(C.shape[1]):
        C[u,u] = np.sqrt((2*u+1)*(2*J-2*u))
        if u+1 < C.shape[0]:
            C[u+1,u] = -np.sqrt((2*u+2)*(2*J-2*u-1))
    w, V = np.linalg.eigh(C.T@C)
    speeds = np.sqrt(w)
    p = sigma/speeds
    # Riemann mass for F at the cut. The exterior flux is
    # i*sigma*sqrt(H)*(F - 2*incoming). Solve simultaneously for all channels.
    d = np.exp(loggamma(R+1.5)-loggamma(R+1)+loggamma(R+J+2)-loggamma(R+J+1.5))
    end = np.flatnonzero(i == R)
    X, Y = np.meshgrid(end, end)
    boundary = sp.csc_matrix(((1j*sigma*d*((V*speeds)@V.T)).ravel(),
                              (X.ravel(), Y.ravel())), shape=(len(i), len(i)))
    coord = cap/R if right else R
    rhs = np.zeros((len(i), len(w)), complex)
    rhs[end] = -2j*sigma*np.sqrt(d)*V*(speeds*coord**(-1j*p))
    M = (A.T@A-sigma**2*sp.eye(len(i))-boundary).tocsc()
    sol = splu(M, permc_spec='NATURAL').solve(rhs)
    F = np.sqrt(d)*V.T@sol[end]
    measured = (F-np.diag(coord**(-1j*p)))*coord**(-1j*p[:,None])
    pred = np.array([reflection(J, round(v)/2, q, m, n, k) for v,q in zip(speeds,p)])
    return (np.max(abs(np.diag(measured)-pred)),
            np.max(abs(measured-np.diag(np.diag(measured)))))


if __name__ == '__main__':
    cases = [(0.5,0,0.5), (1,0,0), (1.5,3,0.5), (2,1,1), (2.5,1,3.5),
             (3,2,3), (3.5,2,0.5), (4,0,2), (4.5,4,2.5), (5,2,2)]
    print('  J   m    n    sigma     R    max diagonal error   max mixing')
    for J,m,n in cases:
        for sigma in (0.37, 1.11):
            for R in (512, 4096):
                a,b = measure(J,m,n,R,sigma)
                print(f'{J:3.1f}  {m:2}  {n:3.1f}    {sigma:.2f}  {R:4}         {a:10.3e}    {b:10.3e}')

    print('  J   k   sigma    cap    cut    max diagonal error   max mixing')
    for J,k in [(0.5,0.5),(1,0),(1.5,-1.5),(2,1),(2.5,0.5),(3,-2),(3.5,3.5),(4,0)]:
        m, n = 0, J%1
        for cap in (4096, 65536):
            R = round(np.sqrt(cap))
            a,b = measure(J,m,n,R,0.63,k,cap)
            print(f'{J:3.1f} {k:4.1f}  0.63   {cap:5}   {R:4}         {a:10.3e}    {b:10.3e}')
