"""The three pairings for unequal outer spins, and what is left of the first two.

Floating point. Needs NumPy and SciPy. No proof uses these numbers.

The matrices here do not use the grid formula of the paper. All pair Casimirs
come from 6j symbols in the basis |l23, l45>, and 8T is built from their
commutators. Part 1 compares them with the full tensor product for small spins.
Part 2 repeats measure.py for unequal outer spins.
Part 3 takes R = log(l23+1/2) + log(l34+1/2) - log(2B+1) on low states. It
extrapolates the first two moments of R in 1/log(2B+1) and compares them with
the values psi((1+|k+r|)/2), psi((1+|k-r|)/2), each with weight 1/2, where
k = j2+j4-j3-j5 and r is the frequency of the level.
"""
import math
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from scipy.linalg import null_space, solveh_banded
from scipy.optimize import brentq
from scipy.special import digamma, loggamma

np.seterr(all="ignore")


def sign(x):
    return np.where(np.round(x).astype(int) % 2 == 0, 1., -1.)


def core(kind, a, b, c):
    """{a b c; 1 e f} for (e,f) = (c,b), (c-1,b), (c-1,b-1), (c-1,b+1)."""
    s = a+b+c
    if kind == "00":
        v = -2*(b*(b+1)+c*(c+1)-a*(a+1))/np.sqrt(
            2*b*(2*b+1)*(2*b+2)*2*c*(2*c+1)*(2*c+2))
    else:
        top, bot = {
            "-0": (2*(s+1)*(s-2*a)*(s-2*b)*(s-2*c+1), 2*b*(2*b+1)*(2*b+2)),
            "--": (s*(s+1)*(s-2*a-1)*(s-2*a), (2*b-1)*2*b*(2*b+1)),
            "-+": ((s-2*b-1)*(s-2*b)*(s-2*c+1)*(s-2*c+2),
                   (2*b+1)*(2*b+2)*(2*b+3))}[kind]
        v = np.sqrt(np.maximum(top, 0)/(bot*(2*c-1)*2*c*(2*c+1)))
    return np.nan_to_num(sign(s)*v, nan=0., posinf=0., neginf=0.)


def six(a, b, c, de, df):
    """{a b c; 1 c+de b+df} for de, df in -1, 0, 1."""
    if de == 0 and df == 0:
        return core("00", a, b, c)
    if de == -1:
        return core({0: "-0", -1: "--", 1: "-+"}[df], a, b, c)
    if df == -1:
        return core("-0" if de == 0 else "-+", a, c, b)
    return six(a, c+de, b+df, -df, -de)


class Five:
    """Invariants of (J; j2, j3, j4, j5) in the basis l = l23, c = l45."""

    def __init__(self, J, j2, j3, j4, j5):
        self.J, self.j = J, (None, J, j2, j3, j4, j5)
        L, lo, hi = np.arange(abs(j2-j3), j2+j3+.5), abs(j4-j5), j4+j5
        l, c = [], []
        for d in np.arange(-J, J+.5):
            x = L-d
            ok = (x > lo-.1) & (x < hi+.1) & (L+x > J-.1) & (abs((x-lo) % 1) < .1)
            l.append(L[ok])
            c.append(x[ok])
        l, c = np.concatenate(l), np.concatenate(c)
        o = np.lexsort((c, l))
        self.l, self.c, self.n = l[o], c[o], len(l)

    def reduced(self, a, b, second, x, dx):
        y = x+dx
        f = np.sqrt((2*x+1)*(2*y+1))
        if second:
            return sign(a+b+y+1)*f*six(a, b, y, -dx, 0)*math.sqrt(b*(b+1)*(2*b+1))
        return sign(a+b+x+1)*f*six(b, a, y, -dx, 0)*math.sqrt(a*(a+1)*(2*a+1))

    def dot(self, p, q):
        """J_p.J_q for p in {2,3}, q in {4,5}."""
        l, c, R, C, V = self.l, self.c, [], [], []

        def key(l, c):
            return np.round(2*l).astype(np.int64)*10**8+np.round(2*c).astype(np.int64)
        k = key(l, c)
        for dl in (-1, 0, 1):
            for dc in (-1, 0, 1):
                want = key(l+dl, c+dc)
                pos = np.searchsorted(k, want) % self.n
                ok = k[pos] == want
                v = (sign(l+c+dc+self.J)*six(self.J, c+dc, l+dl, -dl, -dc)
                     * self.reduced(self.j[2], self.j[3], p == 3, l, dl)
                     * self.reduced(self.j[4], self.j[5], q == 5, c, dc))
                R.append(pos[ok])
                C.append(np.flatnonzero(ok))
                V.append(v[ok])
        return sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(C))),
                             shape=(self.n, self.n))

    def casimir(self, p, q):
        if (p, q) == (2, 3):
            return sp.diags(self.l*(self.l+1)).tocsr()
        if (p, q) == (4, 5):
            return sp.diags(self.c*(self.c+1)).tocsr()
        a, b = self.j[p], self.j[q]
        return 2*self.dot(p, q)+(a*(a+1)+b*(b+1))*sp.identity(self.n, format="csr")

    def T8(self):
        A, B = self.casimir(2, 3), self.casimir(4, 5)
        a, b, d = self.dot(3, 4), self.dot(3, 5), self.dot(2, 5)
        return (-4j*(A@(a+b)-(a+b)@A+a@B-B@a+B@d-d@B)).tocsr()


def spin_matrices(js):
    """The spin matrices of every factor on the full tensor product."""
    dims, ops = [round(2*j+1) for j in js], []
    for i, j in enumerate(js):
        m = np.arange(j, -j-.5, -1)
        p = np.diag(np.sqrt(j*(j+1)-m[1:]*(m[1:]+1)), 1)
        left, right = np.eye(math.prod(dims[:i])), np.eye(math.prod(dims[i+1:]))
        ops.append([np.kron(np.kron(left, x), right)
                    for x in ((p+p.T)/2, (p-p.T)/2j, np.diag(m))])
    return ops


def cross(a, b):
    return [a[1]@b[2]-a[2]@b[1], a[2]@b[0]-a[0]@b[2], a[0]@b[1]-a[1]@b[0]]


def product_space(js):
    """8T and the pair Casimirs on invariants, from the spin matrices."""
    ops = spin_matrices(js)
    tot = [sum(o[k] for o in ops) for k in range(3)]
    Q = null_space(sum(t@t for t in tot), rcond=1e-9)
    u, v = cross(ops[1], ops[2]), cross(ops[3], ops[4])
    T = sum(ops[0][k]@(u[k]+v[k]) for k in range(3))

    def cas(p, q):
        s = [ops[p-1][k]+ops[q-1][k] for k in range(3)]
        return Q.conj().T@sum(x@x for x in s)@Q
    return 8*Q.conj().T@T@Q, cas


def predicted(J, out, M, count=4):
    """The low levels (q, r, j) of the phase rule."""
    a, b, c, d = out
    D = [abs(a+b-c-d), abs(a+c-b-d), abs(a+d-b-c)]
    if J % 1:
        like = [x for x in out if x % 1 == a % 1]
        other = [x for x in out if x % 1 != a % 1]
        if len(like) == 1:
            like, other = other, like
        u = [round(sum(like)-2*p-other[0]-.5) for p in like]
    rec = []
    for r in np.arange(J, 0, -1):
        if J % 1:
            i = round(r-.5)
            delta = sum(i < x or (i >= abs(x) and (i-x) % 2 == 0) for x in u) % 2
        else:
            delta = sum(r >= x+1 and round(r-x-1) % 2 == 0 for x in D) % 2

        def g(x, p):
            return loggamma(x+1j*p).imag

        def f(p):
            return (p*math.log(M)-2*g(J+1, p)+2*(g(r, p)+g(r+1, p))
                    - sum(g((1+abs(x-r))/2, p/2)+g((1+x+r)/2, p/2) for x in D))
        for j in range(1, count+1):
            top = 1.
            while f(top) < math.pi*(j-delta/2):
                top *= 1.5
            p = brentq(lambda p: f(p)-math.pi*(j-delta/2), 1e-9, top)
            rec.append((4*r*p*M, r, j))
    return sorted(rec)[:count]


def log_apply(ab, v, top, h=.55):
    """log(A) v for a positive banded A with spectrum in [1/4, top]."""
    out, V = np.zeros_like(v), np.c_[v.real, v.imag]
    for s in np.exp(np.arange(-26, math.log(top)+27, h)):
        c = ab.copy()
        c[-1] += s
        x = solveh_banded(c, V, check_finite=False, overwrite_ab=True)
        out += h*s*(v/(1+s)-(x[:, 0]+1j*x[:, 1]))
    return out


def two_moments(J, out, r):
    """Mean of R and of R^2 on the first level of frequency r."""
    F, M = Five(J, *out), 2*sorted(out)[1]+1
    q = [x[0] for x in predicted(J, out, M) if x[1] == r][0]
    A = (F.casimir(3, 4)+.25*sp.identity(F.n)).tocoo()
    u = int((A.col-A.row).max())
    ab, k = np.zeros((u+1, F.n)), A.col >= A.row
    ab[u+A.row[k]-A.col[k], A.col[k]] = A.data[k]
    v = sla.eigsh(F.T8().tocsc(), k=1, sigma=q*(1+1e-7),
                  v0=np.ones(F.n, complex))[1][:, 0]
    w = (np.log(F.l+.5)-math.log(M))*v+.5*log_apply(ab, v, (2*max(out)+2)**2)
    return 1/math.log(M), np.vdot(v, w).real, np.vdot(w, w).real


if __name__ == "__main__":
    print("1. Matrices from 6j symbols against the full tensor product")
    worst = 0
    for js in ((1, 1, 1, 1, 1), (.5, 1, 1.5, 1, 1), (1.5, 1, 1, 1.5, 1),
               (2, 1, 1.5, 1, .5), (1, .5, 1, 1, 1.5)):
        F, (T, cas) = Five(*js), product_space(js)
        t = F.T8().toarray()
        for p, q in ((3, 4), (2, 5), (2, 4), (3, 5)):
            for z in (0, .37):
                A = t+z*F.casimir(p, q).toarray()
                worst = max(worst, abs(np.linalg.eigvalsh(A)
                                       - np.linalg.eigvalsh(T+z*cas(p, q))).max())
    print(f"   largest difference of an eigenvalue: {worst:.0e}")

    print("\n2. One state, three pairings. Offsets are j2,j3,j4,j5 minus B.")
    print("   J  offsets             level    B    E(X)    ||X+Y-1||  "
          "||Z24-|2X-1|||  ||Z35-|2X-1|||")
    for J, off, i in ((1.5, (0, 1, 2, .5), 0), (2, (0, 2, 1, 1), 0),
                      (2, (0, 2, 1, 1), 1), (1, (0, .5, 0, .5), 0)):
        for B in (16, 64, 256):
            out = [B+o for o in off]
            F, L = Five(J, *out), math.log(2*B+1)
            e, V = np.linalg.eigh(F.T8().toarray())
            v = V[:, np.argmin(abs(e-predicted(J, out, 2*B+1)[i][0]))]
            x = np.log1p(F.l)/L

            def act(p, q, g):
                c, U = np.linalg.eigh(F.casimir(p, q).toarray())
                return U@(g(np.sqrt(np.maximum(c+.25, 0))-.5)*(U.T@v))
            y = act(3, 4, lambda l: np.log1p(l)/L)
            z = [act(p, q, lambda l: np.log1p(np.maximum(F.j[p]+F.j[q]-l, 0))/L)
                 for p, q in ((2, 4), (3, 5))]
            err = [np.linalg.norm(y-(1-x)*v)]+[
                np.linalg.norm(w-abs(2*x-1)*v) for w in z]
            print(f"  {J:3} {str(off):20} {i+1}   {B:5d}  {np.vdot(v, x*v).real:.4f}  "
                  f"{err[0]:9.4f}  {err[1]:12.4f}  {err[2]:14.4f}", flush=True)

    print("\n3. What is left: R = log(l23+1/2)+log(l34+1/2)-log(2B+1)")
    print("   J  offsets            r    |k+r| |k-r|   mean: predicted, extrapolated;"
          "   mean square: predicted, extrapolated")
    for J, off, r in ((1, (0, 0, 0, 0), 1), (2, (0, 0, 0, 0), 2),
                      (1, (0, 1, 0, 1), 1), (1, (0, 0, 1, 1), 1),
                      (1, (0, .5, 0, .5), 1), (1.5, (0, 1, 2, .5), 1.5),
                      (.5, (0, 0, 0, .5), .5)):
        rows = []
        for e in (6, 7.5, 9, 10.5, 12, 13.5, 15):
            B = float(round(2**e))
            rows.append(two_moments(J, [B+o for o in off], r))
        x, m1, m2 = np.array(rows).T
        k = off[0]+off[2]-off[1]-off[3]
        a = digamma((1+abs(k+r))/2), digamma((1+abs(k-r))/2)
        fit = [np.polyfit(x[-5:], m[-5:], 4)[-1] for m in (m1, m2)]
        print(f"  {J:3} {str(off):18} {r:3}   {abs(k+r):4}  {abs(k-r):4}   "
              f"{sum(a)/2:8.4f} {fit[0]:8.4f}      {(a[0]**2+a[1]**2)/2:8.4f} {fit[1]:8.4f}"
              f"     at B=32768: {m1[-1]:8.4f} {m2[-1]:8.4f}", flush=True)
