"""An independent count of the unattainable means at the left end.

Floating point, except part 1. Needs NumPy and SciPy, and about five minutes.
No proof uses these numbers.

The full left mean has closed range of codimension n if and only if the ratio
    |mean of HF|^2 / |HF|^2
reaches 1 in exactly n independent directions, over all sources F. Part 2
maximises this ratio over about 400 trial sources. It uses neither the corner
lemma nor the midpoint traces of the paper.

Part 1 is exact. For the free wave sin(rt) at infinity it solves
2 F_st + V F = h(s) as a series in z = exp(-s) and finds the first nonzero
coefficient of h. Part 3 writes the n functions found in part 2 as sums of the
series of part 1 and reads off their orders at z = 0.

Coordinates: a = -log tanh(s/2), b = log tan(t/2), X = a+b, Z = a-b. Then
(sinh s sin t/2) H = A_m^X - A_n^Z with A_d = -D^2 - (d^2-1/4) sech^2.
"""
from fractions import Fraction as Q
import numpy as np
from numpy.polynomial import polynomial as P
from scipy.linalg import qr, solve_triangular


def series(m, n, r, K, one=Q(1)):
    """Coefficients h_0..h_K of the mean forced by sin(rt) at infinity."""
    V = [0]+[one*k*((1-4*m*m)-(-1)**k*(4*n*n-1)) for k in range(1, K+1)]   # V_k sin(kt) z^k
    F, h = [{r: one}], [0*one]
    for k in range(1, K+1):
        c = {}
        for j in range(1, k+1):
            if V[j]:
                for p, f in F[k-j].items():
                    c[abs(j-p)] = c.get(abs(j-p), 0)+V[j]*f/2
                    c[j+p] = c.get(j+p, 0)-V[j]*f/2
        h.append(c.pop(0, 0*one))
        F.append({q: v/(2*k*q) for q, v in c.items() if v})
    return h


def sech(v, odd, x):
    f = np.cosh(x)**(-v)
    return f*np.tanh(x) if odd else f


def dsech(v, odd, x):
    return -v*sech(v, 0, x)+(v+1)*sech(v+2, 0, x) if odd else -v*sech(v, 1, x)


def A(d, v, odd, x):
    c = (v+1)*(v+2) if odd else v*(v+1)
    return -v*v*sech(v, odd, x)+(c-d*d+.25)*sech(v+2, odd, x)


def state(d, j, x):
    """The bound state of A_d at -(j+1/2)^2 and its derivative."""
    k, p = j+.5, np.array([1.])
    for r in range(j+2, d+1):
        dp = P.polyder(p) if len(p) > 1 else np.zeros(1)
        p = P.polyadd((k+r-.5)*np.append(0, p), P.polymul([-1, 0, 1], dp))
    p = p/abs(p).max()
    dp, T, c = P.polyder(p) if len(p) > 1 else np.zeros(1), np.tanh(x), np.cosh(x)
    return c**-k*P.polyval(T, p), c**-k*(P.polyval(T, dp)/c**2-k*T*P.polyval(T, p))


def images(m, n, a, b, R=14, J=14):
    """(sinh s sin t/2) HF for the trial sources F."""
    a, b = np.meshgrid(a, b, indexing="ij")
    X, Z = a+b, a-b
    z, t, o = np.tanh(a/2), 2*np.arctan(np.exp(b)), 2/(np.exp(a)+1)     # o = 1-z
    w = 1/(np.sinh(a)*np.cosh(b))                                       # sinh s sin t
    V = (n*n-.25)/np.cosh(Z)**2-(m*m-.25)/np.cosh(X)**2
    th = 2*np.arcsin(np.sqrt(np.clip(o, 0, 1)))                         # cos th = 2z-1
    st = np.where(np.sin(th) > 1e-12, np.sin(th), 1)
    out = []
    for r in range(1, R+1):             # sin(rt) (T_j(2z-1)-1)
        for j in range(1, J+1):
            dz = 2*j*np.where(np.sin(th) > 1e-12, np.sin(j*th)/st,
                              np.where(o < .5, j, -j*(-1.)**j))
            out.append(-w*z*dz*r*np.cos(r*t)-2*V*np.sin(j*th/2)**2*np.sin(r*t))
    powers = np.arange(2, 9)/2
    for v in powers:                    # products in X and Z
        for u in powers:
            for p in (0, 1):
                for q in (0, 1):
                    out.append(A(m, v, p, X)*sech(u, q, Z)-sech(v, p, X)*A(n, u, q, Z))
    for d, e, x, y, sg in ((m, n, X, Z, -1), (n, m, Z, X, 1)):
        chi, dchi = .5*(1+sg*np.tanh(b)), .5*sg/np.cosh(b)**2
        for j in range(d):              # homogeneous corner solutions, cut off at the other corner
            f, df = state(d, j, x)
            for u in j+.5+np.arange(4):
                for q in (0, 1):
                    g, dg = sech(u, q, y), dsech(u, q, y)
                    E = -sg*(-(j+.5)**2*f*g-f*A(e, u, q, y))
                    out.append(chi*E-dchi*(df*g+f*dg))
    return out


def solve(m, n):
    """Ratios in decreasing order, and the first n means as functions of z."""
    x, w = np.polynomial.legendre.leggauss(12)
    ed = np.concatenate([np.linspace(0, 4, 17), np.linspace(4, 24, 21)[1:]])
    a = np.concatenate([(q-p)/2*x+(q+p)/2 for p, q in zip(ed[:-1], ed[1:])])
    wa = np.concatenate([(q-p)/2*w for p, q in zip(ed[:-1], ed[1:])])
    hb = .08
    b = np.arange(-34, 34+hb/2, hb)
    E = images(m, n, a, b)
    W = np.sqrt(4*np.sinh(a)*wa)[:, None]*np.sqrt(np.cosh(b)*hb)
    D = np.array([(e*W).ravel() for e in E]).T
    M = np.array([np.sqrt(4/np.pi*np.sinh(a)*wa)*e.sum(1)*hb for e in E]).T
    s = np.sqrt((D**2).sum(0))
    T, piv = qr(D/s, mode="r", pivoting=True, overwrite_a=True)
    T = T[:len(s)]
    k = int((abs(np.diag(T)) > 1e-13*abs(T[0, 0])).sum())
    U, sv, _ = np.linalg.svd(solve_triangular(T[:k, :k], (M/s)[:, piv[:k]].T, trans="T").T,
                             full_matrices=False)
    return sv**2, np.tanh(a/2), U[:, :n]/np.sqrt(wa/np.sinh(a))[:, None]


if __name__ == "__main__":
    print("1. First order in z of the mean forced by sin(rt), r = 1, 2, ... Exact, to order 16.")
    print("   A dot means that the mean vanishes through order 16.")
    for m, n in ((0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 3), (1, 3), (2, 3), (3, 3), (1, 4), (2, 4)):
        got = [next((k for k, v in enumerate(series(m, n, r, 16)) if v), 0) for r in range(1, m+n+4)]
        assert got == [0 if r > n-m and (r-n+m) % 2 else r for r in range(1, m+n+4)]
        print(f"   m={m} n={n}: ", " ".join(str(g) if g else "." for g in got))
    print("2. The largest ratios. The theorem says that exactly n of them are 1.")
    keep = {}
    for m, n in ((0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 3), (1, 3), (2, 3), (3, 3)):
        r, z, h = keep[m, n] = solve(m, n)
        print(f"   m={m} n={n}: ", " ".join(f"{v:.6f}" for v in r[:n]), "| next", f"{r[n]:.4f}", flush=True)
    print("3. Orders at z = 0 of the n functions. First n orders allowed by part 1; singular values")
    print("   of the n by n matrix of coefficients there; relative error of the fit on z < 0.7.")
    for (m, n), (_, z, h) in keep.items():
        if n:
            free = [r for r in range(1, 13) if not (r > n-m and (r-n+m) % 2)]
            sel = z < .7
            B = np.array([P.polyval(z[sel], series(m, n, r, 60, 1.)) for r in free]).T
            c = np.linalg.lstsq(B, h[sel], rcond=None)[0]
            err = np.linalg.norm(B@c-h[sel])/np.linalg.norm(h[sel])
            s = np.linalg.svd(c[:n], compute_uv=False)
            print(f"   m={m} n={n}: ", free[:n], " ".join(f"{v:.3f}" for v in s), f"  error {err:.0e}")
