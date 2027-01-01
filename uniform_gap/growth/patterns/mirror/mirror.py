"""A list of outer spins and its mirror image: finite matrices against the theorems.

Floating point, apart from the exact coefficients of orders.py that part 3 uses. Needs NumPy, SciPy, SymPy and mpmath,
and about ten minutes. No proof uses these numbers.

1. Common spin 1: the shift of the whole list, from spin matrices and from the links of the grid.
2. Common spin 2 and 3: the differences of the squares are not constant.
3. Common spin 1 with unequal spins: the orders 0, 1, 2 of Theorem 1.2 in high precision.
4. Every common spin: the first correction, from 6j symbols and, for larger spins, from the links.
5. Mirror pairs with common spin 2 and 3: which way a level moves.
6. The data of Figure 1.
"""
import itertools
import math
import sys
from pathlib import Path

import mpmath as mp
import numpy as np
import sympy as sy

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path[:0] = [str(here), str(here.parent/"conserved"), str(here.parent/"low-levels")]
import charges                                                # noqa: E402
import levels as L                                            # noqa: E402
import orders                                                 # noqa: E402

np.seterr(all="ignore")


def three(o):
    a, b, c, d = o
    return a+c-b-d, a+d-b-c, a+b-c-d


def product(o):
    return math.prod(three(o))


def mirror(o):
    return tuple(sum(o)/2-v for v in o)


def squares(o):
    """The positive eigenvalues of (2T/A)^2 for J = 1, from the links."""
    a, b, c, d = o
    pts = [(l, m) for l in np.arange(abs(a-b), a+b+.1) for m in np.arange(abs(c-d), c+d+.1) if abs(l-m) <= 1 <= l+m]
    ix = {p: i for i, p in enumerate(pts)}
    K = np.zeros((len(pts),)*2)
    for (l, m), i in ix.items():
        for low, r, s, t in (((l-1, m), l, a, b), ((l, m-1), m, c, d)):
            if low in ix:
                K[ix[low], i] = math.sqrt(2*((1+s+t)**2-r*r)*(r*r-(s-t)**2)/(4*r*r-1)*(l+m-1)*(l+m+2))/2/(1+sum(o)/2)
    w = np.linalg.eigvalsh(1j*(K-K.T))
    return np.sort(w[w > 1e-8])**2


def translation():
    n = pos = 0
    worst = 0
    for o in itertools.combinations_with_replacement(np.arange(0, 2.1, .5), 4):
        r = mirror(o)
        if sum(o) % 1 or min(r) < 0 or max(r) > 2.5:
            continue
        X, Y = charges.small(1, o), charges.small(1, r)
        assert (X is None) == (Y is None)
        if X is None:
            continue
        A = sum(o)/2+1
        u, v = (np.sort(w[w > 1e-7]) for w in (2/A*np.linalg.eigvalsh(M[0]) for M in (X, Y)))
        assert len(u) == len(v)
        n, pos = n+1, pos+len(u)
        if len(u):
            worst = max(worst, abs(v*v-u*u-2*product(o)/A).max())
    print(f"   spin matrices: {n} lists and their mirror images, {pos} positive levels, largest error {worst:.1e}")
    n = pos = move = 0
    worst = 0
    for s in itertools.combinations_with_replacement(range(13), 4):
        o = tuple(v/2 for v in s)
        if sum(o) % 1 or max(o) > sum(o)/2:
            continue
        u, v = squares(o), squares(mirror(o))
        assert len(u) == len(v)
        n, pos, move = n+1, pos+len(u), move+(len(u) > 0 and product(o) != 0)
        if len(u):
            worst = max(worst, abs(v-u-2*product(o)/(1+sum(o)/2)).max())
    print(f"   links, all spins up to 6: {n} lists, {pos} positive levels, xyz not 0 and a level present in {move}, largest error {worst:.1e}")


def not_constant():
    o = (6, 5, 4, 2.)
    A = sum(o)/2+1
    for J in (1, 2, 3):
        u, v = (np.sort(w[w > 1e-7]) for w in (2/A*np.linalg.eigvalsh(1j*charges.dense(J, q)[1]/8) for q in (o, mirror(o))))
        print(f"   J={J}: differences", " ".join(f"{x:.4f}" for x in v*v-u*u), f"  (2xyz/A = {2*product(o)/A:.4f})")


def phase(w, A, xyz):
    g = 1j*w
    return w*mp.log(A)+2*mp.im(mp.loggamma(1+g))-sum(mp.im(2*mp.loggamma(1+g/2) if d == 0 else
                                                           mp.loggamma((abs(d)+g)/2)+mp.loggamma(1+(abs(d)+g)/2)) for d in xyz)


def level(A, j, xyz, guess):
    """u^2 for the j-th level at J = 1 from the three-term recurrence of the finite matrix."""
    x, y, z = xyz
    a, b = A+mp.mpf(z)/2, A-mp.mpf(z)/2
    m, n = abs(x+y)//2, abs(x-y)//2
    lo, hi = max(1, m, n), int(min(a, b))
    row = []
    for r in range(lo, hi+1):
        p, q = (a*a-r*r)*(r*r-m*m), (b*b-r*r)*(r*r-n*n)
        row.append(((p+q)/(2*r*A*A), mp.sqrt(p*q)/(r*A*A)))

    def run(t):
        f0, f1, d0, d1, flips = 0, mp.mpf(1), 0, mp.mpf(0), 0
        for l in range(lo, hi):
            beta = mp.mpf(2*l+1)/(2*l*(l+1))
            (g, h), (g1, k) = row[l-lo], row[l-lo+1]
            k = k or 1
            new, der = ((g+g1-beta*t)*f1-h*f0)/k, ((g+g1-beta*t)*d1-h*d0-beta*f1)/k
            flips += l < hi-1 and new*f1 < 0
            f0, f1, d0, d1 = f1, new, d1, der
        return f1, d1, flips
    t = guess
    for _ in range(20):
        f, d, flips = run(t)
        t -= f/d
        if abs(f/d) < mp.sqrt(mp.eps):
            break
    assert run(t)[2] == j-1
    return t


def high_orders():
    mp.mp.dps = 60
    print("   x,y,z; A; j: error of p^2, and of the theorem with N = 0, 1, 2")
    for xyz in ((1, 3, 2), (1, 3, -2), (2, 4, 6)):
        e, F = ([sy.lambdify(orders.E, f, "mpmath") for f in c[1:]] for c in orders.coeffs(2, xyz[0], xyz[1], abs(xyz[2])))
        half = mp.mpf(sum(v == 0 for v in xyz) % 2)/2
        for A in (257, 1025, 4097):
            for j in (1, 5):
                A = mp.mpf(A)
                pred = []
                p0 = mp.findroot(lambda p: phase(p, A, xyz)-mp.pi*(j-half), mp.pi*(j-half)/(mp.log(A)+1))
                for N in range(3):
                    w = mp.findroot(lambda w: phase(w, A, xyz)-sum(w*F[i](w*w)/A**(2*i+2) for i in range(N))-mp.pi*(j-half), p0)
                    pred.append(w*w-mp.mpf(math.prod(xyz))/A+sum(e[i](w*w)/A**(2*i+2) for i in range(N)))
                u = level(A, j, xyz, pred[-1])
                print(f"   {xyz} A={int(A)} j={j}:", " ".join(mp.nstr(u-v, 3) for v in [p0*p0]+pred), flush=True)


def corrected(J, o, r, j):
    """4T/A from the leading rule, with B_r alone, and with B_r and F_r."""
    A, X, C = sum(o)/2+1, product(o), J*(J+1)
    delta, P = L.rule(J, L.three(o), r)

    def F(w):
        return X*w/2*sum(t*(r+t)*(C-r*(r+t))/((r+t)**2+w*w)**2 for t in (1, -1))

    def B(w):
        return -X*r*w*(2*C-r*r+1+w*w)/(((r-1)**2+w*w)*((r+1)**2+w*w))

    def root(f):
        return L.brentq(lambda p: p*math.log(A)+P(p)+f(p)/A-math.pi*(j-delta/2), 1e-9, 60, xtol=1e-14)
    p, w = root(lambda p: 0), root(F)
    return 2*r*p, 2*r*p+B(p)/A, 2*r*w+B(w)/A


def first_order():
    print("   6j symbols, levels of 4T/A up to 3. Largest A*|level - prediction|: leading rule, with B_r, with B_r and F_r;")
    print("   last, the levels on the side of the leading prediction that the sign of xyz demands")
    for J, off in ((.5, (0, 0, -.5, 0)), (1, (0, 0, 1, 3)), (1.5, (0, 0, -.5, 1)), (1.5, (0, 2, 1, -.5)), (2, (0, 0, 1, 3)),
                   (2, (0, 1, 2, 5)), (2.5, (0, .5, 0, 1)), (3, (0, 0, 1, 3))):
        for B in (32, 128):
            o = tuple(B+x for x in off)
            A, X = sum(o)/2+1, product(o)
            t, q = L.joint(J, o, 3.)
            R = np.round(2*np.sqrt(q+1j*t).real)/2
            e, right = np.zeros(3), 0
            for r in set(R):
                for j, lev in enumerate(np.sort(t[R == r]), 1):
                    c = corrected(J, o, r, j)
                    e = np.maximum(e, [A*abs(lev-x) for x in c])
                    right += X*(lev-c[0]) < 0
            print(f"   J={J:g} B+{off} xyz={X:g} B={B}: {e[0]:.3g} {e[1]:.3g} {e[2]:.3g}   {right} of {len(t)}", flush=True)
    print("   links, first three levels")
    for J, off in ((.5, (0, 0, -.5, 0)), (1.5, (0, 2, 1, -.5)), (2, (0, 0, 1, 3)), (3, (0, 0, 1, 3))):
        for B in (512, 2048, 8192):
            o = tuple(B+x for x in off)
            A = sum(o)/2+1
            lev = L.lowest(J, o, 3)
            c = sorted((corrected(J, o, r, j) for r in np.arange(J, 0, -1) for j in range(1, 5)), key=lambda v: v[2])[:3]
            e = np.max([[A*abs(u-v) for v in w] for u, w in zip(lev, c)], axis=0)
            print(f"   J={J:g} B+{off} B={B}: {e[0]:.3g} {e[1]:.3g} {e[2]:.3g}", flush=True)


def pairs():
    for J, off in ((2, (0, 0, 0, 2)), (2, (0, 0, 1, 3)), (3, (0, 0, 1, 3)), (3, (0, 1, 1, 4))):
        for B in (32, 128):
            o = tuple(B+x for x in off)
            a, b = L.joint(J, o, 3.4), L.joint(J, mirror(o), 3.4)
            good = total = 0
            for w in range(1, J+1):
                u, v = (np.sort(z[0][np.round(np.sqrt(z[1]+1j*z[0]).real) == w]) for z in (a, b))
                k = min(len(u), len(v))
                total, good = total+k, good+((v[:k]-u[:k])*product(o) > 0).sum()
            print(f"   J={J} B+{off} B={B}: {good} of {total} levels move in the direction of the sign of xyz")


def figure():
    o = (6, 5, 4, 2)
    print("   left: J=1, outer spins", o, "and", mirror(o), "squares", np.round(squares(o), 4), np.round(squares(mirror(o)), 4))
    J, off, C = 2, (0, 0, 1, 3), 6
    pts, worst = {1: [], 2: []}, 0
    for B in (800,):
        o = tuple(B+x for x in off)
        A, X = sum(o)/2+1, product(o)
        got = []
        for q in (o, mirror(o)):
            lev = L.below(J, q, 8)
            c = sorted((corrected(J, q, r, j)[2], r, j) for r in (1, 2) for j in range(1, 12))[:len(lev)]
            worst = max(worst, max(abs(u-v[0]) for u, v in zip(lev, c)))
            got.append({v[1:]: u for u, v in zip(lev, c)})
        for r, j in got[0]:
            p = corrected(J, o, r, j)[0]/2/r
            if p < 2 and (r, j) in got[1]:
                pts[r].append((p, A*(got[1][r, j]-got[0][r, j])/X))
    print(f"   right: J=2, outer spins B+{off} with B = 800. Largest distance of a level from its corrected prediction {worst:.1e}")
    A = 2*800+3
    for r in (1, 2):
        print(f"      r={r}, points (p, A(mirror level - level)/xyz):", " ".join(f"({p:.4f},{v:.4f})" for p, v in sorted(pts[r])))
        P = L.rule(J, L.three(o), r)[1]
        out = []
        for p in np.linspace(.04, 2, 50):
            Fr = p/2*sum(t*(r+t)*(C-r*(r+t))/((r+t)**2+p*p)**2 for t in (1, -1))
            Br = -r*p*(2*C-r*r+1+p*p)/(((r-1)**2+p*p)*((r+1)**2+p*p))
            out.append(f"({p:.3f},{-2*Br+4*r*Fr/(math.log(A)+(P(p+1e-5)-P(p-1e-5))/2e-5):.4f})")
        print("      curve at B=800:", " ".join(out))


if __name__ == "__main__":
    for k, (f, name) in enumerate(((translation, "J=1, the mirror image shifts the list of (2T/A)^2 by 2xyz/A"),
                                   (not_constant, "Outer spins 6, 5, 4, 2 and the mirror image 5/2, 7/2, 9/2, 13/2"),
                                   (high_orders, "J=1, unequal spins, high precision: the square u^2 minus the prediction"),
                                   (first_order, "Every J, the correction of order 1/A"), (pairs, "Mirror pairs, levels of 4T/A up to 3.4"),
                                   (figure, "Figure 1")), 1):
        if len(sys.argv) < 2 or str(k) in sys.argv[1:]:
            print(f"{k}. {name}.", flush=True)
            f()
