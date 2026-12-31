"""The second conserved quantity Q of the equal-weight five-spin operator T.

Floating point. Needs NumPy and SciPy. No proof uses these numbers.

T = J1.(J2xJ3+J4xJ5), J = j1. Everything here acts on the multiplicity space of
the spin J in the outer spins j2, j3, j4, j5. The matrices come from spin
matrices (part 1) or from 6j symbols (the other parts, by the class Five of
../three-pairings/leftover.py). They do not use the grid formula of the paper.

Part 1  [T,Q] = 0, the transfer polynomial, and the exchange of two neighbours
Part 2  the digamma sum over the four neighbouring pairs commutes for equal spins
Part 3  its value against 2 log M + 2 Re psi((1+r+ip)/2)
Part 4  polynomial solutions of the Baxter equation, and the sum from their zeros
Part 5  two levels exchange their order near B = 178426, and Q tells them apart
"""
import itertools
import math
import sys
from pathlib import Path

import mpmath as mp
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from scipy.linalg import eigh, null_space
from scipy.special import digamma as psi, loggamma

sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"three-pairings"))
import leftover

np.seterr(all="ignore")
PAULI = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]


def cas(j):
    return j*(j+1)


def dot(a, b):
    return sum(x@y for x, y in zip(a, b))


def cross(a, b):
    return [a[1]@b[2]-a[2]@b[1], a[2]@b[0]-a[0]@b[2], a[0]@b[1]-a[1]@b[0]]


def spins(js):
    d, out = [round(2*j+1) for j in js], []
    for i, j in enumerate(js):
        m = np.arange(j, -j-.5, -1)
        p = np.diag(np.sqrt(cas(j)-m[1:]*(m[1:]+1)), 1)
        left, right = np.eye(math.prod(d[:i])), np.eye(math.prod(d[i+1:]))
        out.append([np.kron(np.kron(left, x), right)
                    for x in ((p+p.T)/2, (p-p.T)/2j, np.diag(m))])
    return out


def local(u, s):
    """u + i sigma.J on spinor x physical space"""
    n = len(s[0])
    return u*np.eye(2*n)+1j*sum(np.kron(PAULI[k], s[k]) for k in range(3))


def small(J, o):
    """T, Q and the error of the transfer polynomial on highest vectors of spin J"""
    S = spins(o)
    tot = [sum(s[k] for s in S) for k in range(3)]
    n = len(tot[0])
    P = null_space(np.vstack([tot[0]+1j*tot[1], tot[2]-J*np.eye(n)]), rcond=1e-9)
    if P.shape[1] == 0:
        return None
    a, b, c, e = S

    def red(M):
        return P.conj().T@M@P
    T = red(-dot(tot, [x+y for x, y in zip(cross(a, b), cross(c, e))]))
    Q = red(dot(a, b)@dot(c, e)-dot(a, c)@dot(b, e)+dot(a, e)@dot(b, c))
    err = 0
    for u in (.3, 1.1+.4j):
        L = local(u, a)@local(u, b)@local(u, c)@local(u, e)
        t = red((L[:n, :n]+L[n:, n:])/2)
        one = np.eye(P.shape[1])
        err = max(err, abs(t-(u**4-.5*(cas(J)-sum(map(cas, o)))*u*u)*one+u*T-Q).max())
    return T, Q, err


def exchange_error(j, k, s, u):
    """U L_a(u+s/2) L_b(u-s/2) U* against the same factors in reverse order"""
    a, b = spins([j, k])
    w, V = np.linalg.eigh(sum(m@m for m in (x+y for x, y in zip(a, b))))
    l = np.round(2*(-.5+np.sqrt(np.maximum(w, 0)+.25)))/2
    ph = (-1.)**np.round(l-abs(j-k))*np.exp(-2j*loggamma(1+l+1j*s).imag)
    U = np.kron(np.eye(2), (V*ph)@V.conj().T)
    A, B = local(u+s/2, a), local(u-s/2, b)
    return abs(U@A@B@U.conj().T-B@A).max()


def dense(J, o):
    F = leftover.Five(J, *o)
    A, B = cas(F.l), cas(F.c)
    d = {k: np.asarray(F.dot(*k).todense()) for k in ((2, 4), (2, 5), (3, 4), (3, 5))}
    dA, dB = A[:, None]-A[None], B[:, None]-B[None]
    K = -4*(dA*(d[3, 4]+d[3, 5])-dB*d[3, 4]+dB*d[2, 5])            # 8T = iK
    Q = np.diag((A-cas(o[0])-cas(o[1]))*(B-cas(o[2])-cas(o[3]))/4)
    Q += -d[2, 4]@d[3, 5]+d[2, 5]@d[3, 4]
    return F, K, Q, d


def neighbours(F, d, o, f=lambda l: psi(1+l)):
    def fun(C):
        w, V = eigh(C)
        return (V*f(-.5+np.sqrt(np.maximum(w, 0)+.25)))@V.T
    one = np.eye(F.n)
    return (np.diag(f(F.l)+f(F.c))+fun(2*d[3, 4]+(cas(o[1])+cas(o[2]))*one)
            + fun(2*d[2, 5]+(cas(o[0])+cas(o[3]))*one))


def rel(X, Y):
    def size(Z):
        return np.linalg.norm(Z-np.trace(Z)/len(Z)*np.eye(len(Z)))
    return np.linalg.norm(X@Y-Y@X)/size(X)/size(Y)


def reading(J, o, w, q):
    """square root of (cal Q + i cal T) from the eigenvalues w of 8T and q of Q-SaSb/4"""
    A = (sum(o)+2)/2
    z = 8/A**2*q+cas(J)+(o[0]-o[1])**2+(o[2]-o[3])**2-1
    return np.sqrt(z+1j*w/(2*A))


def baxter(J, o, T, Q):
    """Linear system for a polynomial q of degree S = sum(o)-J in
    2 t(u) q(u) = prod(u+i j) q(u-i) + prod(u-i j) q(u+i)."""
    S, I = round(sum(o)-J), mp.mpc(0, 1)

    def mul(p, q):
        r = [mp.mpc(0)]*(len(p)+len(q)-1)
        for i, x in enumerate(p):
            for k, y in enumerate(q):
                r[i+k] += x*y
        return r
    up, dn = [mp.mpc(1)], [mp.mpc(1)]
    for j in o:
        up, dn = mul(up, [I*j, 1]), mul(dn, [-I*j, 1])
    t = [2*Q, -2*T, -(cas(J)-sum(map(cas, o))), 0, 2]
    M = mp.matrix(S+5, S+1)
    for k in range(S+1):
        for sgn, p in ((-1, up), (1, dn)):
            shift = [mp.binomial(k, i)*(sgn*I)**(k-i) for i in range(k+1)]
            for i, x in enumerate(mul(p, shift)):
                M[i, k] += x
        for i, x in enumerate(t):
            M[i+k, k] -= x
    return M


def joint(T, Q):
    w, V = np.linalg.eigh(T+.1234567*Q)
    return [(np.vdot(v, T@v).real, np.vdot(v, Q@v).real, v) for v in V.T]


def sparse(J, o):
    """8T = iK with the commutators taken entry by entry, so that nothing large cancels"""
    F = leftover.Five(J, *o)
    A, B = cas(F.l), cas(F.c)
    d = {k: F.dot(*k).tocoo() for k in ((2, 4), (2, 5), (3, 4), (3, 5))}

    def com(m, w):
        return sp.coo_matrix((m.data*w(m.row, m.col), (m.row, m.col)), shape=m.shape).tocsr()
    K = -4*(com(d[3, 4], lambda i, j: (A[i]-A[j])-(B[i]-B[j]))
            + com(d[3, 5], lambda i, j: A[i]-A[j])+com(d[2, 5], lambda i, j: B[i]-B[j]))
    return F, A, B, {k: v.tocsr() for k, v in d.items()}, K


def two_levels(B0, guess):
    J, o = 1.5, (B0, B0, B0-.5, B0+1)
    F, A, B, d, K = sparse(J, o)
    n, M = F.n, 2*B0+1
    s = guess*2*M*(1+1e-4)
    lu = sla.splu((1j*K-s*sp.identity(n)).tocsc(), permc_spec="NATURAL")
    op = sla.LinearOperator((n, n), matvec=lambda x: lu.solve(x.astype(complex).ravel()), dtype=complex)
    mu, V = sla.eigsh(op, k=2, which="LM", tol=1e-14, v0=np.random.default_rng(5).normal(size=n))
    for i in np.argsort(s+1/mu):
        x = V[:, i]/np.linalg.norm(V[:, i])
        w = np.vdot(x, 1j*(K@x)).real
        res = np.linalg.norm(1j*(K@x)-w*x)/(2*M)
        Sa, Sb = cas(o[0])+cas(o[1]), cas(o[2])+cas(o[3])
        q = (np.abs(x)**2*(A*B-A*Sb-B*Sa)).sum()/4
        q += -np.vdot(d[2, 4]@x, d[3, 5]@x).real+np.vdot(d[2, 5]@x, d[3, 4]@x).real
        z = reading(J, o, w, q)
        print("%8d  %.10f   %.4f  %.4f   %.0e" % (B0, w/(2*M), z.real, z.imag, res), flush=True)


if __name__ == "__main__":
    print("Part 1. Spin matrices, outer spins up to 2, all J with at least two states")
    n = worst = poly = 0
    for o in itertools.product((.5, 1, 1.5, 2), repeat=4):
        if math.prod(2*x+1 for x in o) > 200:
            continue
        for J in np.arange(.5, 4.1, .5):
            if (J+sum(o)) % 1 or J > sum(o):
                continue
            s = small(J, o)
            if s is None or len(s[0]) < 2:
                continue
            T, Q, err = s
            n, worst, poly = n+1, max(worst, abs(T@Q-Q@T).max()), max(poly, err)
    print("cases %d   largest entry of [T,Q] %.0e   largest error of the polynomial %.0e" % (n, worst, poly))
    ex = max(exchange_error(j, k, s, u) for j in (.5, 1, 1.5, 2) for k in (.5, 1, 1.5, 2)
             for s in (.7, -1.9) for u in (.4, 1.3))
    print("exchange of two neighbours, 16 pairs of spins, largest error %.0e" % ex)

    print("\nPart 2. Relative size of the commutator of the digamma sum with 8T and with Q")
    print("  J   outer spins          states   with 8T   with Q    log(1+l) in place of psi(1+l), with 8T")
    for J, o in ((1, (1,)*4), (2, (2,)*4), (1, (3,)*4), (3, (2.5,)*4), (2, (6,)*4),
                 (1, (2, 2, 2, 3)), (1, (1, 1, 2, 2)), (1, (1, 2, 1, 2)), (1.5, (1, 1.5, 1, 2))):
        F, K, Q, d = dense(J, o)
        S, L = neighbours(F, d, o), neighbours(F, d, o, lambda l: np.log(1+l))
        print("%4.1f  %-20s %4d     %.0e     %.0e     %.0e" % (J, o, F.n, rel(S, K), rel(S, Q), rel(L, K)))

    print("\nPart 3. Four equal spins B, first positive levels. E = value of the digamma sum, M = 2B+1")
    print(" J    B    r + ip read from T and Q    E-2log M      2Re psi((1+r+ip)/2)   spread of the sum")
    for J, B0, k in ((1, 16, 2), (1, 64, 2), (1, 256, 2), (2, 64, 3), (2, 200, 3), (3, 64, 4)):
        o = (B0,)*4
        F, K, Q, d = dense(J, o)
        w, V = eigh(1j*K)
        S = neighbours(F, d, o)
        i0 = np.searchsorted(w, 1e-6*w[-1])
        for i in range(i0, i0+k):
            x = V[:, i]
            Sx = S@x
            E = np.vdot(x, Sx).real
            z = reading(J, o, w[i], np.vdot(x, Q@x).real-cas(B0)**2)
            print("%2d %5d    %.4f + %.4f i       %+.7f      %+.7f             %.0e" % (
                J, B0, z.real, z.imag, E-2*math.log(2*B0+1), 2*psi((1+z)/2).real, np.linalg.norm(Sx-E*x)))

    print("\nPart 4. Baxter equation at the joint eigenvalues of (T,Q)")
    print("  J   outer spins          degree  states   singular value: least   next    least at a wrong Q")
    mp.mp.dps = 40
    for J, o in ((1, (1, 1, 1, 1)), (.5, (1, 1, 1.5, 1)), (1.5, (1, 1.5, 1, 1)),
                 (1, (.5, 1.5, 1, 2)), (2, (1.5, 1, 1.5, 1))):
        T, Q, _ = small(J, o)
        ev = joint(T, Q)
        sv = [mp.svd_c(baxter(J, o, a, b), compute_uv=False) for a, b, _ in ev]
        bad = mp.svd_c(baxter(J, o, ev[0][0], ev[0][1]+.05), compute_uv=False)
        S = round(sum(o)-J)
        print("%4.1f  %-20s %4d   %4d              %.0e            %.0e     %.0e" % (
            J, o, S, len(ev), max(float(s[S]) for s in sv), min(float(s[S-1]) for s in sv), float(bad[S])))
    print("four equal spins B: the digamma sum against 4 psi(2B+1) - sum B/(z^2+B^2) over the zeros z")
    print("(the formula has no meaning if z = iB and z = -iB are zeros; such states are counted apart)")
    for J, B0 in ((1, 1), (2, 1.5), (1, 2), (3, 2), (2, 2)):
        o, worst, apart = (B0,)*4, 0, 0
        F, K, Q, d = dense(J, o)
        S = neighbours(F, d, o)
        for a, b, x in joint(1j*K/8, Q):
            M = baxter(J, o, a, b)
            n = M.cols-1
            c = mp.lu_solve(M[:, :n], -M[:, n])          # monic polynomial
            z = mp.polyroots([1]+[c[i] for i in range(n-1, -1, -1)], maxsteps=500, extraprec=200)
            if min(abs(v*v+B0*B0) for v in z) < 1e-6:
                apart += 1
                continue
            val = 4*psi(2*B0+1)-complex(mp.fsum(B0/(v*v+B0*B0) for v in z))
            worst = max(worst, abs(val-np.vdot(x, S@x)))
        print("  J %d  B %.1f  states %2d  counted apart %d  largest difference of the others %.0e" % (
            J, B0, F.n, apart, worst))

    print("\nPart 5. J = 3/2, outer spins (B, B, B-1/2, B+1), M = 2B+1, two neighbouring positive levels of 8T")
    print("       B  8T/(2M)        Re z    Im z     residual/(2M),  z = square root of cal Q + i cal T")
    for B0, g in ((512, .6), (65536, .35), (178425, .32137), (178426, .32137)):
        two_levels(B0, g)
