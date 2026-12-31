"""What two neighbouring pair spins measure on a low state: finite numbers.

Floating point. Needs NumPy and SciPy. No proof uses these numbers.

J = j1 and the outer spins j2, j3, j4, j5 are B plus fixed offsets, B the second
smallest. M = 2B+1, L = log M, D = log(1+l23)+log(1+l34)-L and H = l15-j5.
The operator 8T and all pair Casimirs come from 6j symbols, by the class Five of
../three-pairings/leftover.py, without the grid formula. The logarithm of l34 is
applied to a vector by an integral over resolvents, so that large B can be used.

Part 1  the first positive level for J = 1 and four equal spins
Part 2  the same for outer spins B, B, B+1, B, with two different digammas
Part 3  the lowest levels of D for three spins, and the length of the box that each shows
Part 4  the probabilities of these levels on the state
Part 5  the constants for J = 1 and four equal spins
"""
import math
import sys
from pathlib import Path

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from scipy.linalg import eigh, eigh_tridiagonal, solveh_banded
from scipy.optimize import brentq
from scipy.special import digamma as psi, roots_jacobi, zeta

sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"three-pairings"))
import leftover

np.seterr(all="ignore")
GAMMA = np.euler_gamma


def cas(j):
    return j*(j+1)


def nodes(top, h=.5):
    """log(1/2+sqrt(y)) = log(3/2) + sum of w (1/(t+1) - 1/(t+y)), y = k(k+1)+1/4"""
    t = np.exp(np.arange(-30, 2*math.log(top)+36, h))
    return t, h*t*np.arctan(2*np.sqrt(t))/math.pi


def state(J, o, theta, r):
    """First positive level near the predicted one, and D and H applied to it"""
    F = leftover.Five(J, *o)
    A, B, n = cas(F.l), cas(F.c), F.n
    d = {k: F.dot(*k).tocoo() for k in ((2, 4), (2, 5), (3, 4), (3, 5))}

    def com(m, w):
        return sp.coo_matrix((m.data*w(m.row, m.col), (m.row, m.col)), shape=m.shape).tocsr()
    K = -4*(com(d[3, 4], lambda i, j: (A[i]-A[j])-(B[i]-B[j]))
            + com(d[3, 5], lambda i, j: A[i]-A[j])+com(d[2, 5], lambda i, j: B[i]-B[j]))
    M = 2*sorted(o)[1]+1
    L = math.log(M)
    pred = 4*M*r*theta/L
    one = sp.identity(n)
    lu = sla.splu((1j*K-1.05*pred*one).tocsc())
    op = sla.LinearOperator((n, n), matvec=lambda x: lu.solve(x.astype(complex).ravel()), dtype=complex)
    mu, V = sla.eigsh(op, k=4, which="LM", ncv=min(60, n-1), tol=1e-12,
                      v0=np.random.default_rng(3).normal(size=n))
    w = 1.05*pred+1/mu
    i = min((w[k], k) for k in range(4) if w[k] > .3*pred)[1]
    x = V[:, i]/np.linalg.norm(V[:, i])
    C34 = (2*d[3, 4]+(cas(o[1])+cas(o[2]))*one).tocsc()
    C15 = (sp.diags(A+cas(o[2]))+2*(d[2, 4]+d[3, 4])).tocsr()
    out = (np.log(1+F.l)-L+math.log(1.5))*x
    for t, q in zip(*nodes(2*M)):
        lu = sla.splu(C34+(.25+t)*sp.identity(n, format="csc"))
        out = out+q*(x/(t+1)-lu.solve(x.real.copy())-1j*lu.solve(x.imag.copy()))
    rows = []
    kap = o[0]+o[2]-o[1]-o[3]
    for h in np.arange(-J, J+.5):
        y, z = x, out
        for q in np.arange(-J, J+.5):
            if q != h:
                y, z = [(C15@v-cas(o[3]+q)*v)/(cas(o[3]+h)-cas(o[3]+q)) for v in (y, z)]
        m = np.vdot(y, y).real
        mean = np.vdot(y, z).real/m
        rows.append((h, m, mean, np.vdot(z, z).real/m-mean**2, psi((1+abs(kap-h))/2)))
    e = np.vdot(x, out).real
    return L, e, np.vdot(out, out).real-e*e, rows


def pair(a, b, c, g):
    """k(k+1), k the spin of b and c, in the basis l of a and b, total spin g"""
    l = np.arange(max(abs(a-b), abs(c-g)), min(a+b, c+g)+.5)
    di = cas(b)+cas(c)-np.divide((cas(l)+cas(b)-cas(a))*(cas(l)+cas(c)-cas(g)), 2*cas(l),
                                 out=np.zeros(len(l)), where=l > 0)
    q = l[1:]
    of = -np.sqrt((q*q-(a-b)**2)*((a+b+1)**2-q*q)*(q*q-(c-g)**2)*((c+g+1)**2-q*q))
    return l, di, of/np.sqrt(4*q*q-1)/(2*q)


def full(a, b, c, g, M):
    l, di, of = pair(a, b, c, g)
    w, V = eigh_tridiagonal(di, of)
    D = (V*np.log(.5+np.sqrt(np.maximum(w, 0)+.25)))@V.T
    D[np.diag_indices(len(l))] += np.log(1+l)-math.log(M)
    return l, D


def lowest(off, B, k):
    """k lowest levels of D for three spins, by Lanczos on the resolvent integral"""
    M = 2*B+1
    L = math.log(M)
    l, di, of = pair(*(B+x for x in off))
    if len(l) < 1500:
        return L, eigh(full(*(B+x for x in off), M)[1], eigvals_only=True, subset_by_index=[0, k-1])
    t, q = nodes(M, .6)
    X = np.log(1+l)-L+math.log(1.5)+(q/(t+1)).sum()
    ab = np.zeros((2, len(l)))
    ab[0, 1:] = of

    def act(v):
        v = v.ravel()
        out = X*v
        for s, w in zip(t, q):
            ab[1] = di+.25+s
            out = out-w*solveh_banded(ab, v, check_finite=False)
        return out
    v0 = np.sin(math.pi*np.log(1+l)/L)/np.sqrt(1+l)
    w = sla.eigsh(sla.LinearOperator((len(l),)*2, matvec=act, dtype=float), k=k, which="SA",
                  v0=v0, ncv=26, tol=1e-9, return_eigenvectors=False)
    return L, np.sort(w)


def modes(J, o, r, count=5):
    """Probabilities of the lowest levels of D on the state, given H = r and H = -r"""
    F = leftover.Five(J, *o)
    A, B, n = cas(F.l), cas(F.c), F.n
    d = {k: np.asarray(F.dot(*k).todense()) for k in ((2, 4), (2, 5), (3, 4), (3, 5))}
    dA, dB = A[:, None]-A[None], B[:, None]-B[None]
    w, V = eigh(-4j*(dA*(d[3, 4]+d[3, 5])-dB*d[3, 4]+dB*d[2, 5]))
    x = V[:, np.searchsorted(w, 1e-6*w[-1])]
    M = 2*sorted(o)[1]+1
    e, U = eigh(2*d[3, 4]+(cas(o[1])+cas(o[2]))*np.eye(n))
    D = (U*np.log(.5+np.sqrt(np.maximum(e, 0)+.25)))@U.T+np.diag(np.log(1+F.l)-math.log(M))
    C = 2*(d[2, 4]+d[3, 4])+np.diag(A+cas(o[2]))
    out = []
    for h in (r, -r):
        P = np.eye(n)
        for q in np.arange(-J, J+.5):
            if q != h:
                P = P@(C-cas(o[3]+q)*np.eye(n))/(cas(o[3]+h)-cas(o[3]+q))
        y = P@x
        lift = 1e3*(np.eye(n)-(P+P.T)/2)               # moves the other sectors away
        _, W = eigh(P@D@P.T+lift, subset_by_index=[0, count-1])
        out.append(np.abs(W.T@y)**2/np.vdot(y, y).real)
    return out


def law(theta, count=5):
    s = np.arange(1, count+1)
    up, dn = 4*(math.pi*s)**2*(1-(-1.)**s*math.cos(theta)), ((math.pi*s)**2-theta**2)**2
    return np.where(np.abs(math.pi*s-theta) < 1e-9, .5, up/np.where(dn == 0, 1, dn))


if __name__ == "__main__":
    print("Part 1. J = 1, outer spins B, B, B, B. gamma = Euler's constant")
    print("              all sectors                        given H = 1                given H = 0")
    print("      B   L(mean+gamma)  L var    L P(H=0)   L(mean+gamma)  L var     mean    2nd moment")
    for B in (64, 256, 1024, 4096, 16384):
        L, e, v, R = state(1, (B,)*4, math.pi/2, 1)
        z, p = R[1], R[2]
        print("%7d   %.4f       %.4f    %.4f     %.4f       %.4f   %+.4f   %.4f" % (
            B, L*(e+GAMMA), L*v, L*z[1], L*(p[2]+GAMMA), L*p[3], z[2], z[3]+z[2]**2), flush=True)
    print("  limit   1.4453       0.7546    1          1.3681       0.4986   -0.5      0.5")

    print("\nPart 2. J = 1, outer spins B, B, B+1, B. Probability of H = h and mean of D given h")
    print("      B     h = 1: prob.   mean     h = -1: prob.   mean     h = 0: prob.")
    for B in (64, 256, 1024, 4096, 16384):
        L, e, v, R = state(1, (B, B, B+1, B), math.pi, 1)
        print("%7d       %.4f    %+.4f       %.4f     %+.4f      %.4f" % (
            B, R[2][1], R[2][2], R[0][1], R[0][2], R[1][1]), flush=True)
    print("  limit       0.5       %+.4f       0.5        %+.4f      0" % (psi(.5), psi(1.5)))

    print("\nPart 3. Three spins. The three lowest levels of D as 4 L^2 (level - psi(q)) / (pi^2 zeta(3,q)); limits 1, 4, 9")
    print("      B     nu=0                     nu=1                     nu=2")
    shift = []
    for B in (128, 512, 2048, 8192, 32768):
        row = []
        for nu, off in ((0, (0, 0, 0, 0)), (1, (0, 0, 0, 1)), (2, (1, 0, 1, 0))):
            q = (1+nu)/2
            L, w = lowest(off, B, 3)
            row += list(4*L*L*(w-psi(q))/(math.pi**2*zeta(3, q)))
            for s, e in enumerate(w, 1):
                p = brentq(lambda p: psi(q+.5j*p).real-e, 1e-9, 40)
                shift.append((nu, p, math.pi*s/p-L, B, s))
        print("%7d  " % B+"  ".join("%6.3f %6.3f %6.3f" % tuple(row[i:i+3])+"  " for i in (0, 3, 6)), flush=True)
    print("the same levels as Re psi(q+ip/2) with p (L+c) = pi s, sorted by p")
    for nu in (0, 1, 2):
        P = np.array(sorted(x[1:] for x in shift if x[0] == nu))
        print("  nu=%d  p c (B,s): " % nu+"  ".join("%.4f %+.4f (%d,%d)" % tuple(x) for x in P))
        for least in (128, 512):
            x, y = P[P[:, 2] >= least][:, :2].T
            print("        B >= %d: largest distance of c from one cubic polynomial in p  %.4f" % (
                least, abs(np.polyval(np.polyfit(x, y, 3), x)-y).max()), flush=True)

    print("\nPart 4. J = 1. Probabilities of the levels s = 1..5 of D, given H = 1 and H = -1")
    for name, off, th in (("B,B,B,B", (0, 0, 0, 0), math.pi/2), ("B,B,B+1,B", (0, 0, 1, 0), math.pi)):
        for B in (64, 256, 512):
            a, b = modes(1, tuple(B+x for x in off), 1)
            print("%-10s B=%4d   " % (name, B)+" ".join("%.4f" % v for v in a)+"    "+" ".join("%.4f" % v for v in b), flush=True)
        print("%-10s limit    " % name+" ".join("%.4f" % v for v in law(th)))

    print("\nPart 5. The constants for J = 1 and four equal spins")
    N = 1500                                            # rows of the Jacobi matrix, nu = mu = 1
    x, wt = roots_jacobi(4000, 1, 1)
    x01, wt = (1-x)/2, wt/8
    P = np.zeros((N, len(x)))
    P[0] = 1/math.sqrt(wt.sum())

    def al(n):
        return math.sqrt(n*(n+2)/((2*n+1)*(2*n+3)))
    P[1] = x*P[0]/al(1)
    for n in range(1, N-1):
        P[n+1] = (x*P[n]-al(n)*P[n-1])/al(n+1)
    k = np.arange(1, N+1)
    om = np.sqrt((2*k+1)/(k*(k+1)))
    print("  row sums of the limiting matrix, by quadrature, against the formula for b")
    for l in (1, 2, 5, 10):
        s = .5*(P*(wt*np.log(x01)*P[l-1])).sum(1)@om/om[l-1]+math.log(1+l)+GAMMA
        print("    l=%2d   %.5f   %.5f" % (l, s, math.log(l+1)-.5*(psi(l)+psi(l+2))))
    l = np.arange(1, 8e6)
    u, b = (2*l+1)/(l*(l+1)), np.log(l+1)-.5*(psi(l)+psi(l+2))
    C, V = (u*b).sum(), (u*b*b).sum()
    print("  C = %.5f  V = %.5f  C+gamma-1/2 = %.5f  V+1/2-gamma+gamma^2 = %.5f" % (
        C, V, C+GAMMA-.5, V+.5-GAMMA+GAMMA**2))
    print("  gamma + sum (2l+1)/(l(l+1)) (log(1+l)-psi(1+l)) = %.5f" % (GAMMA+(u*(np.log(1+l)-psi(1+l))).sum()))
