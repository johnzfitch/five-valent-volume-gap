"""Tests of the theorems on computed obstructions.

Floating point. Needs NumPy and SciPy, and about five minutes. No proof uses
these numbers.

Method A computes the n obstructions for nine pairs (m, n) from about 400 trial
sources, as in ../boundary/count.py. It uses neither the orders nor any formula
of this paper. Method B is for m = n. It solves the scalar integral equation
of Section 7 outwards from the physical boundary and uses no trial sources.

1. The orders 0, 2, ..., 2n-2 at the physical boundary.
2. The leading constant in the cost of a long interval.
3. The scalar equation, and the agreement of the two methods.
4. The number of zeros of an obstruction.
"""
import itertools
import os
import sys

import numpy as np
from numpy.polynomial import legendre, polynomial
from scipy.linalg import qr, solve_triangular
from scipy.special import hyp2f1

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "boundary"))
from count import images, series          # noqa: E402

PAIRS = (0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 3), (1, 3), (2, 3), (3, 3)


def nodes():
    """Quadrature in a = -log tanh(s/2). Returns nodes, weights, panel edges."""
    x, w = np.polynomial.legendre.leggauss(12)
    ed = np.concatenate([[0, 1/64, 1/32, 1/16, 1/8], np.linspace(.25, 4, 16), np.linspace(4, 24, 21)[1:]])
    a = np.concatenate([(q-p)/2*x+(q+p)/2 for p, q in zip(ed[:-1], ed[1:])])
    return a, np.concatenate([(q-p)/2*w for p, q in zip(ed[:-1], ed[1:])]), ed


def method_a(m, n):
    """Obstructions on the nodes, orthonormal in L2(ds), and the values 1-B on (0,Y) at the edges."""
    a, wa, ed = nodes()
    hb = .08
    b = np.arange(-34, 34+hb/2, hb)
    E = images(m, n, a, b)
    W = np.sqrt(4*np.sinh(a)*wa)[:, None]*np.sqrt(np.cosh(b)*hb)
    size = np.array([np.linalg.norm(e*W) for e in E])
    D = np.empty((W.size, len(E)), order="F")
    for i, e in enumerate(E):
        D[:, i] = (e*W).ravel()/size[i]
    M = np.array([np.sqrt(4/np.pi*np.sinh(a)*wa)*e.sum(1)*hb for e in E]).T/size
    del E
    T, piv = qr(D, mode="r", pivoting=True, overwrite_a=True, check_finite=False)
    T = T[:len(size)]
    k = int((abs(np.diag(T)) > 1e-13*abs(T[0, 0])).sum())
    G = solve_triangular(T[:k, :k], M[:, piv[:k]].T, trans="T").T
    U, sv, _ = np.linalg.svd(G, full_matrices=False)
    cut = {e: np.sort(1-np.linalg.svd(G[a > e], compute_uv=False)[:n]**2)[::-1] for e in ed[1:9]}
    return U[:, :n]/np.sqrt(wa/np.sinh(a))[:, None], sv**2, cut


def midpoint(m, n, s):
    """The derivatives of the traces P_j = v_mj v_nj in the middle of the strip."""
    p, out = np.tanh(s/2), []

    def v(l, j):                          # power series of exp((j+1/2)x) v_lj(x) in p^2 = exp(-2x)
        c = [1.]
        for q in range(1, 60):
            c.append(-(l*l-.25)*sum((-1)**(r-1)*r*c[q-r] for r in range(1, q+1))/(q*(q+j+.5)))
        return np.array(c)
    for j in range(n):
        c = polynomial.polymul(v(m, j), v(n, j))[:60]
        i = 2*j+2*np.arange(60)
        out.append(polynomial.polyval(p*p, c*(i+1))*p**(2*j)*(1-p*p)/2)
    return np.array(out).T


def method_b(n, smin=1e-3, smax=5., width=.12, K=8):
    """March c(s) outwards. On (0, smin) it is s^(2j), j < n."""
    t = np.arange(-38, 38, .125)
    wy, sy2 = .125/(2*np.cosh(t))*2/np.pi, 1/(1+np.exp(-2*t))     # tan y = exp(t), y uniform on (0, pi/2)
    nu, (x, w) = n-.5, legendre.leggauss(K)
    I = np.array([[legendre.legval(xi, legendre.legint([0]*k+[1], lbnd=-1)) for k in range(K)] for xi in x])
    I = I@np.linalg.inv(legendre.legvander(x, K-1))

    def kernel(s0, s):
        R, U = 1/np.sinh(s0)**2, 1/np.sinh(s)[..., None]**2
        F = hyp2f1(nu+1, -nu, 2, (U-R)*sy2/(U*sy2+1))
        return 2*R*np.sqrt(1+R)*nu*(nu+1)*(F*sy2/(1+R*sy2)*wy).sum(-1)
    first = (x+1)/2*smin
    S, W, C = [first], [w/2*smin], [np.array([(first/smin)**(2*j) for j in range(n)]).T]
    ed = np.arange(np.log(smin), np.log(smax)+width, width)
    for l, r in zip(ed[:-1], ed[1:]):
        s = np.exp((l+r)/2+(r-l)/2*x)
        ds = s*(r-l)/2
        Sp, Wp, Cp = np.concatenate(S), np.concatenate(W), np.concatenate(C)
        rhs = np.array([(kernel(si, Sp)*Wp)@Cp for si in s])
        A = np.array([I[i]*kernel(s[i], s)*ds for i in range(K)])
        S.append(s), W.append(w*ds), C.append(np.linalg.solve(np.eye(K)-A, rhs))
    return np.concatenate(S[1:]), np.concatenate(W[1:]), np.concatenate(C[1:])


def angle(A, B, w):
    """Sine of the largest angle between two spaces of functions with the weights w."""
    q = [np.linalg.qr(X*np.sqrt(w)[:, None])[0] for X in (A, B)]
    return np.sqrt(max(0, 1-np.linalg.svd(q[0].T@q[1], compute_uv=False)[-1]**2))


def leading(m, n, z, h):
    """Orders at infinity, and coefficients of h_1, ..., h_n of the theorem on the cost."""
    d = [r for r in range(1, 13) if not (r > n-m and (r-n+m) % 2)]
    H = [series(m, n, r, 60, 1.) for r in d]
    co = np.linalg.lstsq(np.array([polynomial.polyval(z[z < .7], c) for c in H]).T, h[z < .7], rcond=None)[0]
    T = np.array([[sum(co[i, q]*H[i][k] for i in range(len(d))) for q in range(n)] for k in d[:n]])
    v = [None]*n
    for j in reversed(range(n)):
        v[j] = np.linalg.solve(np.array([*T[:j+1], *v[j+1:]]), np.eye(n)[j])
    return d[:n], np.array([np.linalg.norm(q) for q in v])


def dets(H, step):
    """Signs of det(h_i(s_k)) over all increasing tuples of nodes, rows normalised."""
    H = H[::step]/np.linalg.norm(H[::step], axis=1)[:, None]
    D = np.linalg.det(H[np.array(list(itertools.combinations(range(len(H)), H.shape[1])))])
    return max(D.max(), 0), max(-D.min(), 0)


def three_zeros(s, H):
    """A member of the space with three sign changes, as clear as possible.

    The function is divided by the length of the vector (h_1, h_2, h_3)(s). Returns the zeros and
    the largest absolute values of this quotient on the four intervals between them."""
    H, best = H/np.linalg.norm(H, axis=1)[:, None], (0, None, None)
    for th in np.linspace(0, np.pi, 181):
        for ph in np.linspace(0, np.pi, 181):
            f = H@[np.sin(th)*np.cos(ph), np.sin(th)*np.sin(ph), np.cos(th)]
            k = np.nonzero(np.diff(np.sign(f)))[0]
            if len(k) == 3:
                parts = [abs(q).max() for q in np.split(f, k+1)]
                if min(parts) > best[0]:
                    best = min(parts), [s[i]-f[i]*(s[i+1]-s[i])/(f[i+1]-f[i]) for i in k], parts
    return best[1:]


if __name__ == "__main__":
    a, wa, ed = nodes()
    s, z, ws = 2*np.arctanh(np.exp(-a)), np.tanh(a/2), wa/np.sinh(a)
    got = {}
    print("1. Sine of the largest angle between the obstructions and the derivatives of the traces on (0,b).")
    print("   m n | the n values of B nearest to 1, and the next | b = 0.8, 0.4, 0.2, 0.1")
    for m, n in PAIRS:
        h, val, cut = got[m, n] = method_a(m, n)
        an = [angle(h[s < b], midpoint(m, n, s[s < b]), ws[s < b]) for b in (.8, .4, .2, .1)]
        print(f"   {m} {n} |", " ".join(f"{v:.6f}" for v in val[:n]), "|", f"{val[n]:.4f} |", " ".join(f"{v:.3f}" for v in an), flush=True)
    print("2. Eigenvalues of 1-B on (0,Y) divided by the prediction. Values below 3e-5 are left out.")
    Y = {e: 2*np.arctanh(np.exp(-e)) for e in ed[1:9]}
    for m, n in PAIRS:
        h, _, cut = got[m, n]
        d, norm = leading(m, n, z, h)
        for j in range(n):
            pre = np.prod([((d[j]-d[i])/(d[j]+d[i]))**2 for i in range(j)])/(2*d[j]*norm[j]**2)
            row = [(Y[e], cut[e][j], pre*np.exp(-2*d[j]*Y[e])) for e in cut]
            print(f"   m={m} n={n} order {d[j]}, norm {norm[j]:.5f}:", " ".join(f"Y={y:.2f} {l/p:.3f}" for y, l, p in row if p > 3e-5))
    print("3. Largest |integral| / integral of |.| in the scalar equation, over 15 lower limits, and")
    print("   the sine of the largest angle between the spaces of methods A and B on 0.05 < s < 4.5.")
    y = (np.arange(4000)+.5)*np.pi/8000
    T, march = 1/np.sin(y)**2, {}
    for n in (1, 2, 3):
        h, worst = got[n, n][0], 0
        for e in ed[1:16]:
            q = np.nonzero((a > e) & (s > 1e-6))[0]
            R, U = 1/np.sinh(Y.get(e, 2*np.arctanh(np.exp(-e))))**2, 1/np.sinh(s[q])**2
            ker = np.array([hyp2f1(.5-n, n+.5, 1, (u-R)/(u+T)).mean() for u in U])*ws[q]
            worst = max(worst, (abs(ker@h[q])/(abs(ker)@abs(h[q]))).max())
        sb, wb, c = march[n] = method_b(n)
        q = (sb > .05) & (sb < 4.5)
        ha = np.array([np.interp(sb[q], s[::-1], h[::-1, j]) for j in range(n)]).T
        print(f"   n={n}: {worst:.1e}   {angle(c[q], ha, wb[q]):.1e}", flush=True)
    print("4. Largest positive and largest negative determinant over tuples of nodes in 0.03 < s < 4.5.")
    q = (s > .03) & (s < 4.5)
    for m, n in PAIRS:
        if n > 1:
            print(f"   A, m={m} n={n}: + %.3f  - %.3f" % dets(got[m, n][0][q], 6))
    for n in (2, 3):
        sb, wb, c = march[n]
        k = (sb > .03) & (sb < 4.5)
        march[n] = sb[k], np.linalg.qr(c[k]*np.sqrt(wb[k])[:, None])[0]/np.sqrt(wb[k])[:, None]
        print(f"   B, m={n} n={n}: + %.3f  - %.3f" % dets(march[n][1], 5))
    print("   A member with three zeros for n=3, and its largest relative size on the four intervals")
    order = np.argsort(s[q])
    for name, (x, H) in {**{f"A, m={m}": (s[q][order], got[m, 3][0][q][order]) for m in range(4)}, "B, m=3": march[3]}.items():
        zeros, parts = three_zeros(x, H)
        print(f"   {name}: zeros", " ".join(f"{v:.3f}" for v in zeros), " sizes", " ".join(f"{v:.3f}" for v in parts), flush=True)
