"""The phase rule at fixed common spin against finite matrices.

Floating point. Needs NumPy and SciPy, and about two minutes. No proof uses these numbers.

1. The lowest three levels of 4T/A at large outer spins, from the links of the paper.
2. All levels on the interval (0, 3], counted, with the second conserved quantity.
   These matrices come from 6j symbols (../conserved/charges.py), not from the links.
3. The closest pairs of predictions with different weights, and what the matrices say there.
4. The reflection coefficient of the lower end, from the equation on the infinite grid.
5. A correction for unequal outer spins that is not proved in the paper.
6. The data of Figure 1.
"""
import math
import sys
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.linalg import eig_banded, svd
from scipy.optimize import brentq
from scipy.sparse.linalg import eigsh
from scipy.special import loggamma

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"conserved"))
import charges                                                # noqa: E402

np.seterr(all="ignore")


def lg(x, p):
    """Argument of Gamma(x+ip), continuous in p > 0, starting at p = 0+."""
    return loggamma(x+1j*p).imag if x > 0 else loggamma(x+1j*p).imag-round(loggamma(x+1e-9j).imag/math.pi*2)/2*math.pi


def three(o):
    return abs(o[0]-o[1]), abs(o[2]-o[3]), o[0]+o[1]-o[2]-o[3]


def ratio(J, mnk, r, p):
    """R_0/R_1 = (-1)^delta exp(2iP); R_0 and R_1 at p > 0."""
    m, n, k = mnk

    def F(x, q):
        return np.exp(loggamma(x+1j*q)-loggamma(x-1j*q))

    def D(s):
        return F((1+s+r)/2, p/2)*F((1+s-r)/2, p/2)
    U = F(1+r, p)*F(1-r, p)
    return -U/(F(J+1, p)*D(m-n)*D(m+n)), -F(J+1, p)*D(k)/U


def rule(J, mnk, r):
    """The bit delta_r and the odd phase P_r of the rule."""
    d = [abs(mnk[0]-mnk[1]), mnk[0]+mnk[1], abs(mnk[2])]
    X = [(1+abs(v+s*r))/2 for v in d for s in (-1, 1)]

    def P(p):
        return 2*(lg(r, p)+lg(r+1, p)-lg(J+1, p))-sum(lg(x, p/2) for x in X)
    q = ratio(J, mnk, r, 1e-7)
    delta = int((q[0]/q[1]).real < 0)
    return delta, P


def predictions(J, o, E):
    A = sum(o)/2+1
    out = []
    for r in np.arange(J, 0, -1):
        delta, P = rule(J, three(o), r)
        j = 1
        while True:
            t = math.pi*(j-delta/2)
            hi = .05
            while hi*math.log(A)+P(hi) < t:
                hi *= 1.3
            p = brentq(lambda p: p*math.log(A)+P(p)-t, 1e-12, hi, xtol=1e-15)
            if 2*r*p > E:
                break
            out.append((2*r*p, r, j, p))
            j += 1
    return sorted(out)


def grid(J, m, n, a, b):
    """Sites sorted by N; the real skew matrix of the links. a = None: the infinite grid up to N = b."""
    inf = a is None
    d = np.arange(-J, J+.5)
    top = b+J if inf else a-1
    l = np.repeat(np.arange(m, top+.5), len(d))
    c = l-np.tile(d, len(l)//len(d))
    ok = (c > n-.1) & (l+c > J-.1) & ((l+c+1)/2 < b+.1 if inf else c < b-.9)
    l, c = l[ok], c[ok]
    s = np.lexsort((l, l+c))
    l, c = l[s], c[s]
    A = 1 if inf else (a+b)/2

    def key(l, c):
        return np.round(2*l).astype(np.int64)*2**24+np.round(2*c+8*J+8).astype(np.int64)
    order = np.argsort(key(l, c))
    known = key(l, c)[order]
    R, C, V = [], [], []
    for (x, x0, X, y, dl, dc) in ((l, m, a, c, 1, 0), (c, n, b, l, 0, 1)):
        want = key(l-dl, c-dc)
        i = np.minimum(np.searchsorted(known, want), len(l)-1)
        q = np.nonzero((known[i] == want) & (x > x0+.1))[0]
        e, u, w = x[q]-y[q], x[q], l[q]+c[q]
        f = np.sqrt((1 if inf else X*X-u*u)*(u*u-x0*x0)/(4*u*u-1))
        V.append(f*np.sqrt((J+e)*(J-e+1)*(w-J)*(w+J+1))/A)
        R.append(order[i[q]]), C.append(q)
    K = sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(C))), shape=(len(l),)*2)
    return l, c, K-K.T


def block(J, o):
    m, n, _ = three(o)
    l, c, K = grid(J, m, n, o[0]+o[1]+1, o[2]+o[3]+1)
    odd = np.round(l-c+J).astype(int) % 2 == 1
    return K[~odd][:, odd]


def lowest(J, o, count):
    B = block(J, o)
    G = (B.T@B).tocsc()
    w = eigsh(G+sp.identity(G.shape[0])*1e-3, k=count+3, sigma=0, which="LM", return_eigenvectors=False, tol=1e-13)-1e-3
    w = np.sqrt(np.sort(np.maximum(w, 0)))
    return w[w > 1e-4][:count]


def below(J, o, E):
    """All levels of 4T/A in (0, E], from the links."""
    G = sp.tril((lambda B: B.T@B)(block(J, o)), format="coo")
    band = np.zeros((max(G.row-G.col)+1, G.shape[0]))
    band[G.row-G.col, G.col] = G.data
    w = eig_banded(band, lower=True, select="v", select_range=(1e-7, E*E), eigvals_only=True)
    return np.sqrt(w)


def joint(J, o, E):
    """Levels of 4T/A in (0,E] with the reading of the second conserved quantity, from 6j symbols."""
    _, K, Q, _ = charges.dense(J, o)
    A = sum(o)/2+1
    q = 8/A**2*(Q-(charges.cas(o[0])+charges.cas(o[1]))*(charges.cas(o[2])+charges.cas(o[3]))/4*np.eye(len(Q)))
    q += (charges.cas(J)+(o[0]-o[1])**2+(o[2]-o[3])**2-1)*np.eye(len(Q))
    H = 1j*K/(2*A)
    # a combination of the two commuting matrices separates close levels
    w, V = np.linalg.eigh(H+1e-4*q)
    t = np.einsum("ij,ij->j", V.conj(), H@V).real
    s = (t > 1e-6) & (t <= E)
    return t[s], np.einsum("ij,ij->j", V[:, s].conj(), q@V[:, s]).real


def assign(t, q, pred):
    """Read r from t and q, then number the levels of each weight."""
    err = [0, 0]
    r = np.round(2*np.sqrt(q+1j*t).real)/2
    for w in sorted(set(r)):
        i = np.nonzero(r == w)[0]
        i = i[np.argsort(t[i])]
        p = [x for x in pred if x[1] == w]
        for k, x in zip(i, p):
            err = [max(err[0], abs(t[k]-x[0])), max(err[1], abs(q[k]-(w*w-x[3]**2)))]
    return err


def lower(J, m, n, r, p, N):
    """R_0 from solutions of the equation on the infinite grid, read at N and N/2 and extrapolated."""
    l, c, K = grid(J, m, n, None, N)
    v, d = (l+c+1)/2, l-c
    top = v.max()
    rows = v < top-.1
    M = (K[rows]-1j*2*r*p*sp.identity(len(l), format="csr")[rows]).toarray()
    U, s, W = svd(M, full_matrices=True)
    null = W[(s > 1e-9*s[0]).sum():].conj().T
    m0 = np.arange(J, -J-.5, -1)
    jx = np.diag(np.sqrt(J*(J+1)-m0[1:]*(m0[1:]+1)), 1)/2
    e, O = np.linalg.eigh(jx+jx.T)
    O = O[:, ::-1]*np.sign(O[0, ::-1])           # columns with positive component at d = J
    got = []
    for R in (top-1-round(top/2), top-1):
        rowsv = []
        for i, dd in enumerate(m0):
            z = (np.round(d-dd, 6) == 0)
            pick = [np.nonzero(z & (abs(v-x) < .1))[0] for x in (R, R-.5, R+.5)]
            rowsv.append(np.sqrt(R)*null[pick[0][0]] if len(pick[0]) else
                         (np.sqrt(R-.5)*null[pick[1][0]]+np.sqrt(R+.5)*null[pick[2][0]])/2)
        Y = np.array(rowsv)
        w = [x for x in m0 if x > 0]
        a = np.array([O[:, i]@Y*R**(-1j*r*p/m0[i]) for i in range(len(w))])
        b = np.array([O[:, len(m0)-1-i]@Y*(-1)**round(2*J)*R**(1j*r*p/m0[i]) for i in range(len(w))])
        k = w.index(r)
        # combination without the other weights: 2 unknown coefficients per other weight are matched in the least squares sense
        other = np.vstack([np.delete(a, k, 0), np.delete(b, k, 0)])
        x = svd(other)[2][-1].conj() if len(other) else np.eye(null.shape[1])[0]
        got.append((a[k]@x)/(b[k]@x))
    h = (top-1)/(top-1-round(top/2))
    return (h*got[1]-got[0])/(h-1)


if __name__ == "__main__":
    print("1. Level of 4T/A minus prediction, first three levels, from the links.")
    for J, off in ((.5, (0, 0, 0, -.5)), (1, (0, 0, 0, 0)), (1, (0, 0, 0, 1)), (1.5, (0, 0, -.5, 1)), (2, (0, 0, 0, 0)), (2, (0, 1, -1, 2))):
        for B in (64, 1024, 16384):
            o = tuple(B+x for x in off)
            w, y = lowest(J, o, 3), predictions(J, o, 6)[:3]
            print(f"   J={J:g} B+{off} B={B}:", " ".join(f"{a:.6f} {a-x[0]:+.1e}" for a, x in zip(w, y)), flush=True)
    print("2. Levels in (0,3]: number found, number from the formula, largest errors of the level and of")
    print("   the second quantity, least distance of two predictions.")
    for J, off in ((1, (0, 0, 0, 0)), (1, (0, 0, 0, 1)), (1.5, (0, 0, -.5, 1)), (2, (0, 0, 0, 0)), (2, (0, 1, 0, 1)), (2, (0, 0, 1, 3)), (2.5, (0, .5, 0, 1))):
        for B in (32, 128) if J > 1 else (32, 128, 256):
            o = tuple(B+x for x in off)
            t, q = joint(J, o, 3)
            pr = predictions(J, o, 3.5)
            A, tot = sum(o)/2+1, 0
            for r in np.arange(J, 0, -1):
                delta, P = rule(J, three(o), r)
                tot += math.floor((math.log(A)*1.5/r+P(1.5/r))/math.pi+delta/2)
            y = np.array([x[0] for x in pr if x[0] <= 3])
            e = assign(t, q, pr)
            gap = np.diff(y).min() if len(y) > 1 else float("nan")
            print(f"   J={J:g} B+{off} B={B}: {len(t)} {tot}   {e[0]:.1e} {e[1]:.1e}   {gap:.1e}", flush=True)
    print("3. J=3/2, outer spins B, B, B-1/2, B+1 with B <= 400 in steps of 1/2: the closest predictions below 3.")
    off, best = (0, 0, -.5, 1), []
    for B in np.arange(8, 400.1, .5):
        o = tuple(B+x for x in off)
        pr = predictions(1.5, o, 3)
        best += [(abs(x[0]-y[0]), B, x, y) for x, y in zip(pr[:-1], pr[1:])]
    for g, B, x, y in sorted(best, key=lambda v: v[0])[:4]:
        t, q = joint(1.5, tuple(B+v for v in off), 3)
        print(f"   B={B:g}: predictions {x[0]:.5f} (r={x[1]:g}) {y[0]:.5f} (r={y[1]:g})")
        for k in np.sort(np.argsort(abs(t-x[0]))[:2]):
            z = np.sqrt(q[k]+1j*t[k])
            print(f"      level {t[k]:.5f}, r+ip read from both quantities {z.real:.4f}+{z.imag:.4f}i")
    print("4. Reflection coefficient of the lower end: from the infinite grid (N up to 160), and the formula.")
    for J, m, n, r, p in ((.5, 0, .5, .5, .4), (.5, 1, 1.5, .5, .9), (1, 0, 0, 1, .3), (1, 1, 2, 1, .7), (1, .5, .5, 1, .7), (1, .5, 1.5, 1, .4),
                          (1.5, 1, .5, .5, .3), (1.5, 1, .5, 1.5, .3), (2, 1, 1, 1, .5), (2, 1, 1, 2, .3)):
        x, y = lower(J, m, n, r, p, 160+n), ratio(J, (m, n, 0 if J % 1 == 0 else .5), r, p)[0]
        print(f"   J={J:g} m={m:g} n={n:g} r={r:g} p={p:g}: {x.real:+.4f}{x.imag:+.4f}i  {y.real:+.4f}{y.imag:+.4f}i  difference {abs(x-y):.1e}", flush=True)
    print("5. J=1, levels in (0,3.2), x, y, z the three signed differences of two pair sums. Largest difference")
    print("   between (2T/A)^2 and p^2, and between (2T/A)^2 and p^2 - xyz/A.")
    for off in ((0, 0, 0, 1), (0, -1, 0, 2), (0, 0, 1, 3), (0, 0, 0, 3), (0, 2, 1, 5)):
        e = off
        x, y, z = e[0]+e[2]-e[1]-e[3], e[0]+e[3]-e[1]-e[2], e[0]+e[1]-e[2]-e[3]
        for B in (75, 300, 1200):
            o = tuple(B+v for v in off)
            A, w = sum(o)/2+1, below(1, o, 3.2)
            p = np.array([v[3] for v in predictions(1, o, 6)[:len(w)]])
            print(f"   B+{off} xyz={x*y*z:g} B={B}: {abs(w**2/4-p*p).max():.1e} {abs(w**2/4-p*p+x*y*z/A).max():.1e}", flush=True)
    print("6. Figure 1: J=3/2, outer spins B, B, B-1/2, B+1. Levels of 4T/A up to 1.9.")
    for B in (16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024):
        print(f"   {B}:", " ".join(f"{v:.4f}" for v in below(1.5, (B, B, B-.5, B+1), 1.9)))
