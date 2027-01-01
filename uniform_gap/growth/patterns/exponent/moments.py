"""Common spin one and four equal outer spins: finite matrices against the theorems.

Needs NumPy, SymPy and mpmath. About ten seconds. No proof uses these numbers.

1. Levels and energies from 6j symbols against the scalar recurrence and the one-row formula (Proposition 4.1).
2. Level and energy in high precision against Theorem 1.1, truncated after the orders 0 to 3.
3. Theorem 1.4: the moments with whole exponents, for all levels at several sizes.
4. The data of Figure 1.
"""
import sys
from pathlib import Path

import mpmath as mp
import numpy as np
import sympy as sy

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent/"conserved")]
import charges                                                # noqa: E402
import equation                                               # noqa: E402


def psibar(t):
    return mp.digamma(t)+1/(2*mp.mpf(t))


def scalar(A, E):
    """F_0, ..., F_(A-1) with F_1 = 1 from the recurrence, and the flux that must vanish at the last row."""
    ep = mp.mpf(1)/A**2
    F = [mp.mpf(0), mp.mpf(1)]
    flux = 1-ep
    for l in range(1, A):
        flux -= E*(l+mp.mpf(1)/2)/(l*(l+1))*F[l]
        if l < A-1:
            F.append(F[l]+flux/((l+1)*(1-ep*(l+1)**2)))
    return F, flux


def one_row(F, A):
    return psibar(1)+sum((2*l+1)*F[l]*mp.digamma(l+1) for l in range(1, A))/sum((2*l+1)*F[l] for l in range(1, A))


def level(A, guess):
    """Secant steps to a zero of the flux."""
    a, b = guess, guess*(1+mp.mpf(10)**-8)
    fa, fb = scalar(A, a)[1], scalar(A, b)[1]
    for _ in range(40):
        c = b-fb*(b-a)/(fb-fa)
        if abs(c-b) < abs(c)*mp.mpf(10)**(-mp.mp.dps*3//4):
            return c
        a, fa, b, fb = b, fb, c, scalar(A, c)[1]
    raise ArithmeticError("no convergence")


def from_6j():
    mp.mp.dps = 40
    for B in (4.5, 10, 20):
        A = int(2*B+1)
        FF, K, _, d = charges.dense(1, (B,)*4)
        H = charges.neighbours(FF, d, (B,)*4)
        w, V = np.linalg.eigh(1j*K/8*2/A+1e-7*H)
        t = np.einsum("ij,ij->j", V.conj(), 1j*K/4/A@V).real
        h = np.einsum("ij,ij->j", V.conj(), H@V).real
        t, h = t[t > 1e-6], h[t > 1e-6]
        e1 = e2 = 0
        for u, y in zip(t, h):
            E = level(A, mp.mpf(u*u))
            e1, e2 = max(e1, abs(float(mp.sqrt(E))-u)), max(e2, abs(float(one_row(scalar(A, E)[0], A))-y/2))
        print(f"   B={B}: {len(t)} levels, largest difference {e1:.1e}; half-energies, largest difference {e2:.1e}")


def high_precision():
    mp.mp.dps = 70
    e, F, D = ([sy.lambdify(equation.E, f, "mpmath") for f in c[1:]] for c in equation.all_orders(3))
    print("   A, j: error of the level u^2 after the orders 0, 1, 2, 3; then of the half-energy")
    for A in (65, 257, 1025, 4097):
        for j in (1, 5):
            ep, rows = mp.mpf(1)/A**2, []
            for N in range(4):
                w = mp.findroot(lambda w: w*mp.log(A)+2*mp.im(mp.loggamma(1+1j*w))-6*mp.im(mp.loggamma(1+.5j*w))
                                - sum(ep**(n+1)*w*F[n](w*w) for n in range(N))-mp.pi*(j-mp.mpf(1)/2), mp.pi*(j-.5)/(mp.log(A)+1))
                E = w*w
                rows.append((E+sum(ep**(n+1)*e[n](E) for n in range(N)),
                             psibar(A)+mp.re(mp.digamma(1+.5j*w))+sum(ep**(n+1)*D[n](E) for n in range(N))))
            E = level(A, rows[-1][0])
            v, _ = scalar(A, E)
            assert sum(v[l]*v[l+1] < 0 for l in range(1, A-1)) == j-1
            half = one_row(v, A)
            print(f"   {A} {j}:", " ".join(mp.nstr(E-r[0], 3) for r in rows), "|", " ".join(mp.nstr(half-r[1], 3) for r in rows), flush=True)


def states(A):
    """All positive levels u and the vectors F, F_0 = 0, normalised in the weight mu."""
    ep, n = mp.mpf(1)/A**2, A-1
    L = lambda r: r*(1-ep*r*r)                                # noqa: E731
    c = lambda l: mp.mpf(l*(l+1))/(l+mp.mpf(1)/2)             # noqa: E731
    S = mp.zeros(n)
    for l in range(1, A):
        S[l-1, l-1] = c(l)*(L(l)+L(l+1))
        if l < n:
            S[l-1, l] = S[l, l-1] = -mp.sqrt(c(l)*c(l+1))*L(l+1)
    E, V = mp.eigsy(S)
    for i in range(n):
        yield mp.sqrt(E[i]), [mp.mpf(0)]+[V[l-1, i]*mp.sqrt(c(l)/2) for l in range(1, A)]


def crossed(A, u, F):
    """Right side of (1.16) without the sign, the moments, and the largest error of (1.15)."""
    ep = mp.mpf(1)/A**2
    m = [None]+[sum(mp.mpf(2*l+1)/(l*(l+1))*mp.rf(l+1-s, 2*s)*F[l] for l in range(1, A)) for s in range(1, A+1)]
    err = abs(m[A])
    for s in range(1, A):
        r = 4*ep*s*(s+1)*m[s+1]-4*s*s*(1-ep*(2*s*s+2*s+1))*m[s]-(4*s**3*(s-1)*(1-ep*s*s)*m[s-1] if s > 1 else 0)
        err = max(err, abs((r-u*u*m[s])/m[s]))
    a = [None, mp.mpf(1)]
    for s in range(2, A):
        a.append(-a[-1]/(s*(s-1)*(A*A-s*s)))
    return [u/(A*A-1)*sum(a[s]*m[s]*r*mp.fprod(r*r-i*i for i in range(1, s)) for s in range(1, r+1)) for r in range(1, A)], err


def whole():
    mp.mp.dps = 60
    for A in (2, 3, 4, 5, 8, 13, 16, 24):
        worst, signs = 0, ""
        for u, F in states(A):
            G, err = crossed(A, u, F)
            s = 1 if G[0]*F[1] > 0 else -1
            signs += "+" if s > 0 else "-"
            worst = max([worst, err]+[abs(s*G[r-1]-F[r]+F[r-1]) for r in range(1, A)])
        print(f"   A={A}: {len(signs)} levels, largest error {mp.nstr(worst, 2)}, signs {signs}", flush=True)


def figure():
    mp.mp.dps = 60
    A = 24
    u, F = list(states(A))[2]
    ep = mp.mpf(1)/A**2
    G, _ = crossed(A, u, F)
    s = 1 if F[1] > 0 else -1
    print("   A=24, third level. Amplitudes of the spins (l,l) for the pairs 23, 45:")
    print("  ", " ".join(f"({l},{float(s*F[l]*mp.sqrt(mp.mpf(2*l+1)/(l*(l+1)))):.4f})" for l in range(1, A)))
    for name, g in (("Amplitudes of (r-1,r), pairs 23, 45", [F[r]-F[r-1] for r in range(1, A)]), ("The same for the pairs 34, 52, from the moments", G)):
        t = 1 if g[0] > 0 else -1
        print(f"   {name}:")
        print("  ", " ".join(f"({r},{float(t*g[r-1]*mp.sqrt(2*r*(1-ep*r*r))/u):.4f})" for r in range(1, A)))


if __name__ == "__main__":
    for k, (f, name) in enumerate(((from_6j, "6j symbols against the scalar recurrence and the one-row formula"), (high_precision, "High precision"),
                                   (whole, "Whole exponents, all levels"), (figure, "Figure 1")), 1):
        if len(sys.argv) < 2 or str(k) in sys.argv[1:]:
            print(f"{k}. {name}.", flush=True)
            f()
