"""The trial function with quotient below 3.09: writes HalfStrip/NumberTab*.lean, NumberRun*.lean and Number.lean.

    python generators/HalfStrip/number.py            (from lean/) search, then write all files: about two minutes
    python generators/HalfStrip/number.py tables     read the coefficients from HalfStrip/NumberTab*.lean and write the
                                                     same files again; exact arithmetic only, a few seconds

Needs numpy, scipy and python-flint. The search is floating point: it runs with one thread and a fixed start vector, and
gives the same tables again on the machine where they were made (numpy 2.5.0, scipy 1.18.0). With another library the last
digits can differ. The second form does not depend on this. No proof depends on the script: the kernel checks the tables.

The trial function is  F = Z^3 H^2 sum_n P_n(Z) sin((n+1/2)t),  Z = U e^{-s},  H = U^2 + Z^2 - 2 U Z cos t,  with P_n a
polynomial of degree D on each cell and of class C^2. The number of modes depends on the cell. The search takes the lowest
eigenvector in this space. The coefficients are then rounded, with a power of two for each cell, chosen so that the rounding
costs the same in all coefficients. The joins stay exact, because the values and derivatives at the nodes are rounded first.
"""
import os, re, sys
os.environ["OPENBLAS_NUM_THREADS"] = "1"
from functools import reduce
from math import gcd, isqrt, lcm
from pathlib import Path
import numpy as np
from flint import fmpq, fmpz, fmpz_poly as FP

UB, N, UMAX, RATIO, DU, D = 600000, 240, 600, .4, 16, 12   # Z at s = 0, modes, range of sqrt(2) cosh s, cell sizes, degree
EPS, PARTS = 1e-4, 5
ROOT = Path(__file__).resolve().parents[2] / "HalfStrip"

# ---------------------------------------------------------------- the mesh

def phys(x): return (1 + x * x) / 2 / x * 2 ** .5

def mesh():
    """break points in Z; the lengths are 4, 5, 6 or 7 times a power of two"""
    def pick(t):
        e = 0
        while 7.5 * 2 ** e < t: e += 1
        return min((m * 2 ** k for m in (4, 5, 6, 7) for k in range(max(0, e - 1), e + 2)), key=lambda c: abs(c - t))
    zs, Z = [UB], UB
    while phys(Z / UB) <= UMAX:
        x = Z / UB
        if x > .62: t = .1
        else:
            X = (1 + x * x) / 2 / x; X += min(RATIO * X, DU / 2 ** .5); t = x - (X - np.sqrt(X * X - 1))
        Z -= pick(t * UB); zs.append(Z)
    return zs[::-1]

def modes(Z):
    f = lambda U, V: min(.36 * N + 1.5 * U, N - max(0, V - 2.14 * N) * .5)
    u = [phys(z / UB) for z in Z]
    return [int(max(8, min(N, f(u[c], u[c + 1])))) for c in range(len(Z) - 1)]

# ---------------------------------------------------------------- the search

def search(Z, Ns):
    """values u, u_Z, u_ZZ/2 at the nodes and coefficients of x^3 (1-x)^3 P_k(2x-1) in the cells"""
    import scipy.linalg as la, scipy.sparse.linalg as sl
    from numpy.polynomial import polynomial as Po
    tri = lambda A, b, t="N": la.solve_triangular(A, b, lower=True, trans=t)
    nc, z, nb, B = len(Ns), np.array(Z) / UB, D + 1, []
    for e in range(6):
        v = np.zeros(6); v[e] = 1; v0, p0, w0, v1, p1, w1 = v; a, b, c = v1 - v0 - p0 - w0, p1 - p0 - 2 * w0, w1 - w0
        B.append(np.array([v0, p0, w0, 10 * a - 4 * b + c, -15 * a + 7 * b - 2 * c, 6 * a - 3 * b + c]))
    B += [Po.polymul([0, 0, 0, 1, -3, 3, -1.], legendre(k)) for k in range(D - 5)]
    xg, wg = np.polynomial.legendre.leggauss(D + 9); xg, wg = (xg + 1) / 2, wg / 2
    P = np.array([Po.polyval(xg, b) for b in B]); dP = np.array([Po.polyval(xg, Po.polyder(b)) for b in B])
    pad = lambda M, r: np.vstack([M, np.zeros((r - M.shape[0], M.shape[1]))])
    def shift(n, a, b):   # a * (mode n-1) + (mode n+1), with b in the first entry
        M = np.zeros((n + 1, n)); i = np.arange(n); M[i + 1, i] = a; M[i[:-1], i[1:]] = 1; M[0, 0] = b; return M
    def ops(n, x):        # f and g = G0 u + G1 u_x, for the variable x = Z / U
        I = np.eye; C1, C2, C3, S4 = shift(n, 1, -1), shift(n + 1, 1, -1), shift(n + 2, 1, -1), shift(n + 3, -1, 1)
        h1 = (1 + x * x) * pad(I(n), n + 1) - x * C1; h2 = (1 + x * x) * pad(I(n + 1), n + 2) - x * C2; F = h2 @ h1
        dF = (2 * x * pad(I(n + 1), n + 2) - C2) @ h1 + h2 @ (2 * x * pad(I(n), n + 1) - C1)
        f = x ** 3 * F; df = 3 * x * x * F + x ** 3 * dF
        W = (2 * x * pad(I(n + 2), n + 3) + (1 + x * x) * C3) @ f + 4 * x ** 6 * pad(I(n), n + 3)
        fr = (2 * np.arange(n + 2) + 1)[:, None]
        return f, (1 - x * x) / (8 * x * x) * (S4 @ W) + pad(-fr * x * df, n + 4), pad(-fr * x * f, n + 4)
    nN = [0] + [min(Ns[c - 1], Ns[c]) for c in range(1, nc)] + [Ns[-1]]
    noff = list(np.cumsum([0] + [3 * m for m in nN])); nn = noff[-1]
    boff = list(nn + np.cumsum([0] + [(D - 5) * n for n in Ns])); size = boff[-1]
    ns = [1] + [(z[c + 1] - z[c - 1]) / 2 for c in range(1, nc)] + [z[-1] - z[-2]]
    Ks, Ms, maps = [], [], []
    for c in range(nc):
        n = Ns[c]; h = z[c + 1] - z[c]; K = np.zeros((nb, n, nb, n)); M = np.zeros_like(K)
        for q in range(len(xg)):
            x = z[c] + h * xg[q]; f, G0, G1 = ops(n, x); w = wg[q] * h / x; X = w * (G0.T @ G1) / h
            for T, a, b, Y in ((K, P, P, w * (G0.T @ G0)), (K, P, dP, X), (K, dP, P, X.T), (K, dP, dP, w * (G1.T @ G1) / h / h),
                               (M, P, P, w * (f.T @ f))):
                T += np.multiply.outer(np.outer(a[:, q], b[:, q]), Y).transpose(0, 2, 1, 3)
        g = -np.ones((nb, n), int); sc = np.ones((nb, n))
        for e in range(6):
            nd, k = c + (e >= 3), e % 3; m = min(nN[nd], n); sc[e] = (h / ns[nd]) ** k
            g[e, :m] = -1 if nd == nc and k == 0 else noff[nd] + k * nN[nd] + np.arange(m)
        for e in range(6, nb): g[e] = boff[c] + (e - 6) * n + np.arange(n)
        g, sc = g.ravel(), sc.ravel(); s2 = sc[:, None] * sc[None] * (g >= 0)[:, None] * (g >= 0)[None]
        Ks.append(K.reshape(nb * n, -1) * s2); Ms.append(M.reshape(nb * n, -1) * s2); maps.append(g)
    def mul(T, v):
        v = v.ravel(); r = np.zeros(size)
        for c in range(nc): g = maps[c]; k = g >= 0; np.add.at(r, g[k], (T[c] @ np.where(k, v[g], 0))[k])
        return r
    # the inverse of K: the cells are eliminated first, then the nodes one after the other
    dg = np.zeros(size)
    for c in range(nc): g = maps[c]; k = g >= 0; np.add.at(dg, g[k], np.diag(Ks[c])[k])
    dg[dg == 0] = 1; sca = 1 / np.sqrt(dg); nd = [3 * m for m in nN]; eps = 1e-14
    Dg = [np.zeros((m, m)) for m in nd]; Of = [None] * (nc + 1); fac = []
    for c in range(nc):
        g = maps[c]; n = Ns[c]; q = 6 * n; gg = sca[np.maximum(g, 0)]; K = Ks[c] * gg[:, None] * gg[None]
        L = la.cholesky(K[q:, q:] + eps * np.eye(len(g) - q), lower=True); Y = tri(L, K[q:, :q]); S = K[:q, :q] - Y.T @ Y
        fac.append((L, Y)); gl, gr = g[:3 * n], g[3 * n:q]; kl, kr = np.where(gl >= 0)[0], np.where(gr >= 0)[0]
        il, ir = gl[kl] - noff[c], gr[kr] - noff[c + 1]
        Dg[c][np.ix_(il, il)] += S[np.ix_(kl, kl)]; Dg[c + 1][np.ix_(ir, ir)] += S[np.ix_(3 * n + kr, 3 * n + kr)]
        O = np.zeros((nd[c + 1], nd[c])); O[np.ix_(ir, il)] = S[np.ix_(3 * n + kr, kl)]; Of[c + 1] = O
    Ls, Os = [], [None] * (nc + 1)
    for c in range(nc + 1):
        A = Dg[c]
        if c and nd[c - 1]: Os[c] = tri(Ls[c - 1], Of[c].T).T; A = A - Os[c] @ Os[c].T
        if c == nc: k = np.arange(nN[c]); A[k, k] = 1
        Ls.append(la.cholesky(A + eps * np.eye(len(A)), lower=True) if nd[c] else A)
    def solve(r):
        r = r.ravel() * sca; o = np.zeros(size); rn = r[:nn].copy(); tb, ys = [], []
        for c in range(nc):
            L, Y = fac[c]; y = tri(L, r[boff[c]:boff[c + 1]]); tb.append(y); v = Y.T @ y; g = maps[c][:len(v)]; k = g >= 0
            np.add.at(rn, g[k], -v[k])
        for c in range(nc + 1):
            b = rn[noff[c]:noff[c + 1]]
            if Os[c] is not None: b = b - Os[c] @ ys[-1]
            ys.append(tri(Ls[c], b) if len(b) else b)
        x = None
        for c in range(nc, -1, -1):
            b = ys[c]
            if c < nc and Os[c + 1] is not None: b = b - Os[c + 1].T @ x
            x = tri(Ls[c], b, "T") if len(b) else b; o[noff[c]:noff[c + 1]] = x
        for c in range(nc):
            L, Y = fac[c]; g = maps[c][:Y.shape[1]]; o[boff[c]:boff[c + 1]] = tri(L, tb[c] - Y @ np.where(g >= 0, o[g], 0), "T")
        return o * sca
    op = lambda f: sl.LinearOperator((size, size), f, dtype=float)
    v0 = np.random.default_rng(0).standard_normal(size)
    e, V = sl.eigsh(op(lambda v: mul(Ms, v)), k=1, M=op(lambda v: mul(Ks, v)), Minv=op(solve), which="LM", tol=1e-9, ncv=24, v0=v0)
    v = V[:, 0]; v = v * np.sign(v[np.argmax(abs(v))])
    print("search: quotient %.6f, %d unknowns" % (2 / np.sqrt(e[0]), size), flush=True)
    node = [np.array([v[noff[c] + k * nN[c]:noff[c] + (k + 1) * nN[c]] / (ns[c] * UB) ** k for k in range(3)]) for c in range(nc + 1)]
    node[nc][0] = 0
    return node, [v[boff[c]:boff[c + 1]].reshape(D - 5, Ns[c]) for c in range(nc)]

def legendre(k):
    from numpy.polynomial import legendre as Lg, polynomial as Po
    r = np.array([0.])
    for a in Lg.leg2poly(np.eye(k + 1)[k])[::-1]: r = Po.polyadd(Po.polymul(r, [-1, 2.]), [a])
    return r * 64

# ---------------------------------------------------------------- the rounding

def rounded(Z, Ns, sol, S, r):
    """integer polynomials; those of the cell c are multiples of 2^r[c]"""
    node, bub = sol; nc = len(Ns); h = [b - a for a, b in zip(Z, Z[1:])]; L = np.zeros((D - 5, D - 5)); T, nd = [], []
    for k in range(D - 5): L[k, :k + 1] = legendre(k)
    g = [1] + [gcd(h[c - 1], h[c]) for c in range(1, nc)] + [h[-1]]
    rn = [r[0]] + [max(r[c - 1], r[c]) for c in range(1, nc)] + [r[-1]]
    for c in range(nc + 1):
        nd.append([[int(x) << rn[c] for x in np.rint(S / 2. ** rn[c] * node[c][k] * float(g[c]) ** k)] for k in range(3)])
    for c in range(nc):
        q = np.rint(S / 2. ** r[c] * (L.T @ bub[c])); A, B = nd[c], nd[c + 1]; ra, rb = h[c] // g[c], h[c] // g[c + 1]; T.append([])
        for n in range(Ns[c]):
            v0, p0, w0 = (A[0][n], A[1][n] * ra, A[2][n] * ra * ra) if n < len(A[0]) else (0, 0, 0)
            v1, p1, w1 = (B[0][n], B[1][n] * rb, B[2][n] * rb * rb) if n < len(B[0]) else (0, 0, 0)
            a, b, e = v1 - v0 - p0 - w0, p1 - p0 - 2 * w0, w1 - w0
            T[-1].append(FP([v0, p0, w0, 10 * a - 4 * b + e, -15 * a + 7 * b - 2 * e, 6 * a - 3 * b + e]) +
                         FP([0, 0, 0, 1, -3, 3, -1]) * FP([int(x) << r[c] for x in q[:, n]]))
    return T

def exponents(Z, Ns, sol, S):
    q = 8; T0 = rounded(Z, Ns, sol, S, [0] * len(Ns)); T1 = rounded(Z, Ns, sol, S, [q] * len(Ns))
    cost = lambda c, u: integral(energy(Z[c], Z[c + 1] - Z[c], u)[1]) / (Z[c + 1] - Z[c])
    tot = sum((cost(c, T0[c]) for c in range(len(Ns))), fmpq(0))
    k = [float(cost(c, [x - y for x, y in zip(T0[c], T1[c])]) / tot) / 4. ** q for c in range(len(Ns))]
    return [max(0, int(np.floor(.5 * np.log2(EPS * n / sum(Ns) / x) + .5))) for n, x in zip(Ns, k)]

# ---------------------------------------------------------------- exact arithmetic, as in the Lean program

def series(a, h, u):
    Z = FP([a, h]); O = FP(); al, be = UB * UB + Z * Z, -UB * Z; get = lambda v, i: v[i] if i < len(v) else O
    cos = lambda v: [get(v, 1) - v[0]] + [v[i - 1] + get(v, i + 1) for i in range(1, len(v) + 1)]
    sin = lambda v: [get(v, 1) + v[0]] + [get(v, i + 1) - v[i - 1] for i in range(1, len(v) + 1)]
    hop = lambda p, q, v: [p * get(v, i) + q * y for i, y in enumerate(cos(v))]
    f = hop(al, be, hop(al, be, u)); w = [x + 4 * UB ** 3 * Z ** 3 * get(u, i) for i, x in enumerate(hop(2 * UB * Z, al, f))]
    ka, nu = h * (UB * UB - Z * Z), -8 * UB * UB * Z * Z
    return f, [ka * x + nu * (2 * i + 1) * (3 * h * get(f, i) + Z * get(f, i).derivative()) for i, x in enumerate(sin(w))]

def energy(a, h, u):
    f, g = series(a, h, u); Z = FP([a, h]); return Z ** 5 * sum((x * x for x in f), FP()), Z * sum((x * x for x in g), FP())

def integral(p): return sum((fmpq(p[i], i + 1) for i in range(p.degree() + 1)), fmpq(0))

def bits(a, h, u):
    """the length `w` of the digits for `pcell`, from the same bounds"""
    n1 = lambda p: sum(abs(int(x)) for x in p.coeffs()); nn = lambda L: sum(map(n1, L)); Z = FP([a, h])
    al, be = n1(UB * UB + Z * Z), n1(-UB * Z); al1, be1 = n1((Z * Z).derivative()), UB * h; bh = lambda a, b, n: (a + 3 * b) * n
    n0 = nn(u); m1 = bh(al, be, n0); mf = bh(al, be, m1); md1 = bh(al1, be1, n0) + bh(al, be, nn([p.derivative() for p in u]))
    md = bh(al1, be1, m1) + bh(al, be, md1); ms = 3 * (bh(n1(2 * UB * Z), al, mf) + n1(4 * UB ** 3 * Z ** 3) * n0)
    me = (1 + 2 * (len(u) + 2)) * (3 * h * mf + n1(Z) * md); mg = n1(h * (UB * UB - Z * Z)) * ms + n1(8 * UB * UB * Z * Z) * me
    return max(mf, mg).bit_length() * 2

def check_joins(Z, T):
    h = [b - a for a, b in zip(Z, Z[1:])]; O = FP()
    for c in range(-1, len(T)):
        L, M = T[c] if c >= 0 else [], T[c + 1] if c + 1 < len(T) else []
        for n in range(max(len(L), len(M))):
            p, q = L[n] if n < len(L) else O, M[n] if n < len(M) else O
            if c + 1 == len(T): assert p(1) == 0; continue
            for k in range(3): assert p(1) * h[c + 1] ** k == q(0) * (h[c] if c >= 0 else 1) ** k; p, q = p.derivative(), q.derivative()

# ---------------------------------------------------------------- the files

def head(txt, imp): return '/-\n"The Spectrum on the Half-Strip", Section "A convergent family of upper bounds": %s\n-/\n' % txt + "".join("import %s\n" % i for i in imp)

def write(name, txt): (ROOT / name).write_text(txt, encoding="utf-8", newline="\n"); print(name, len(txt) // 1000, "kB")

def main():
    Z = mesh(); Ns = modes(Z); nc = len(Ns); h = [b - a for a, b in zip(Z, Z[1:])]
    if sys.argv[1:] == ["tables"]:
        txt = "".join((ROOT / ("NumberTab%d.lean" % i)).read_text(encoding="utf-8") for i in range(1, PARTS + 1)); T, form = [], []
        for v, r, body in re.findall(r"unps (\d+) (\d+) \d+ tab\d+|def tab\d+ : List Nat := \[([^\]]*)\]", txt):
            if body: lits = [int(x, 16) for x in body.split(",")]
            else:
                v, r = int(v), int(r); H = 1 << v; form.append((v, r))
                T.append([FP([(((s >> (v + 1) * k) & (2 * H - 1)) - H) << r for k in range(D + 1)]) for s in lits])
        assert [len(t) for t in T] == Ns
    else:
        sol = search(Z, Ns); S = 2. ** 48 / max(abs(n[0]).max() for n in sol[0][1:])
        r = exponents(Z, Ns, sol, S); T = rounded(Z, Ns, sol, S, r); m = min(r)
        T = [[FP([x // (1 << m) for x in p.coeffs()]) for p in t] for t in T]; r = [x - m for x in r]
        form = [(max(abs(int(x)) >> a for p in t for x in p.coeffs()).bit_length(), a) for t, a in zip(T, r)]
    check_joins(Z, T)
    k, k2 = 2 * (D + 4) + 1, 2 * (D + 8) + 1; l = reduce(lcm, range(1, k2 + 2)); M, K, w = [], [], []
    for c in range(nc):
        m, q = energy(Z[c], h[c], T[c]); m, q = integral(m) * l, integral(q) * l; assert m.q == q.q == 1
        M.append(int(m.p)); K.append(int(q.p)); w.append(bits(Z[c], h[c], T[c]))
    eM = sum(a * b for a, b in zip(h, M)); eK = sum(-(-a // b) for a, b in zip(K, h))
    q2 = fmpq(4 * eK, 64 * eM) / fmpz(UB) ** 4; e = 10 ** 8; qr = isqrt(int(q2.p * e * e // q2.q)) + 1
    print("certified: quotient < %.8f; %d cells, %d modes at most, %d modes in all cells, digits of up to %d bits"
          % (qr / e, nc, max(Ns), sum(Ns), max(v for v, _ in form) + 1))
    assert q2 < fmpq(309, 100) ** 2
    cut = [0]                                      # cells of the parts, about the same number of modes in each
    for i in range(1, PARTS): cut.append(next(c for c in range(nc) if sum(Ns[:c]) * PARTS >= i * sum(Ns)))
    cut.append(nc)
    for i in range(PARTS):
        s = head("the trial function, part %d of %d (written by\n`generators/HalfStrip/number.py`). One number for each of the "
                 "modes `sin (n + 1/2) t`; `unps` unpacks its coefficients." % (i + 1, PARTS), ["HalfStrip.NumberCode"]) + "\nnamespace HalfStrip.Number\n"
        for c in range(cut[i], cut[i + 1]):
            v, r = form[c]; H = 1 << v
            nums = ["0x%x" % sum(((int(p[j]) >> r) + H) << (v + 1) * j for j in range(D + 1)) for p in T[c]]
            s += "\n/-- the cell %d, `%d ≤ Z ≤ %d` -/\ndef tab%d : List Nat := [\n  %s]\nnoncomputable def T%d := unps %d %d %d tab%d\n" % (
                c, Z[c], Z[c + 1], c, ",\n  ".join(nums), c, v, r, D + 1, c)
        write("NumberTab%d.lean" % (i + 1), s + "\nend HalfStrip.Number\n")
        s = head("the runs of the program, part %d of %d (written by\n`generators/HalfStrip/number.py`). Each statement is one "
                 "evaluation by the kernel." % (i + 1, PARTS), ["HalfStrip.NumberTab%d" % j for j in range(max(1, i), i + 2)])
        s += "\nnamespace HalfStrip.Number\n\nopen SquareRootGrowth.Cert\n\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 800000\n\n"
        for c in range(cut[i], cut[i + 1]):
            s += "theorem run%d : pcell %d %d %d %d %d %d %d\n    %d\n    %d\n    T%d = true := by decide +kernel\n" % (c, UB, Z[c], h[c], l, w[c], k, k2, M[c], K[c], c)
            s += "theorem join%d : jn %d %d %s T%d = true := by decide +kernel\n" % (c, h[c - 1] if c else 1, h[c], "T%d" % (c - 1) if c else "[]", c)
            s += "theorem len%d : tab%d.length ≤ %d := by decide +kernel\n" % (c, c, N)
        if i == PARTS - 1: s += "theorem top : jz T%d = true := by decide +kernel\n" % (nc - 1)
        write("NumberRun%d.lean" % (i + 1), s + "\nend HalfStrip.Number\n")
    s = head("**a trial function whose quotient is\nbelow `3.09`**, checked by the kernel (written by `generators/HalfStrip/number.py`).",
             ["HalfStrip.NumberNorm"] + ["HalfStrip.NumberRun%d" % (i + 1) for i in range(PARTS)])
    s += "\nnamespace HalfStrip\n\nnamespace Number\n\nopen SquareRootGrowth.Cert\n\n"
    for c in range(nc): s += "noncomputable def cl%d : Cl := ⟨%d, %d,\n  %d,\n  %d, T%d⟩\n" % (c, Z[c], h[c], M[c], K[c], c)
    s += "\n/-! The cells in descending order: `L c` starts with the cell `c`. -/\n\nnoncomputable def L0 : List Cl := [cl0]\n"
    for c in range(1, nc): s += "noncomputable def L%d : List Cl := cl%d :: L%d\n" % (c, c, c - 1)
    s += "\n"
    for c in range(nc): s += "theorem ch%d : Ch %d L%d := ⟨by decide, by decide, rfl, %s, jn_sound _ _ join%d⟩\n" % (c, Z[c + 1], c, "ch%d" % (c - 1) if c else "trivial", c)
    s += "\ntheorem good {a h l w k k' v r n : ℕ} {M K : ℤ} {t : List ℕ} (H : pcell %d a h l w k k' M K (unps v r n t) = true)\n    (H' : t.length ≤ %d) : GoodP %d l %d ⟨a, h, M, K, unps v r n t⟩ :=\n  ⟨pcell_sound H, (unps_length v r n t).trans_le H'⟩\n\n" % (UB, N, UB, N)
    for c in range(nc):
        s += "theorem gd%d : ∀ d ∈ L%d, GoodP %d %d %d d := List.forall_mem_cons.2 ⟨good run%d len%d, %s⟩\n" % (c, c, UB, l, N, c, c, "gd%d" % (c - 1) if c else "by simp")
    s += "\n"
    for c in range(nc): s += "theorem low%d : ∀ d ∈ L%d, %d ≤ d.a := List.forall_mem_cons.2 ⟨by decide, %s⟩\n" % (c, c, Z[0], "low%d" % (c - 1) if c else "by simp")
    s += "\ntheorem eM0 : eM L0 = %d := by\n  simp only [L0, eM, cl0]; norm_num\n" % (h[0] * M[0])
    s += "theorem eK0 : eK L0 ≤ %d := by\n  simp only [L0, eK, cl0]; norm_num\n" % -(-K[0] // h[0])
    a, b = h[0] * M[0], -(-K[0] // h[0])
    for c in range(1, nc):
        a += h[c] * M[c]; b0 = b; b += -(-K[c] // h[c])
        s += "theorem eM%d : eM L%d = %d := by\n  rw [L%d, eM, eM%d, cl%d]; norm_num\n" % (c, c, a, c, c - 1, c)
        s += "theorem eK%d : eK L%d ≤ %d := by\n  rw [L%d, eK, cl%d]; refine (add_le_add le_rfl eK%d).trans ?_; norm_num\n" % (c, c, b, c, c, c - 1)
    assert (a, b) == (eM, eK); n = nc - 1
    s += """
end Number

/-- **A trial function with quotient below `3.09`.** -/
theorem exists_trial_309 : ∃ F, SquareRootGrowth.IsTrial F ∧
    2 * SquareRootGrowth.stripNorm (SquareRootGrowth.stripOp (√2) F) / SquareRootGrowth.stripNorm F < 309 / 100 := by
  refine Number.certificate (U := %d) (l := %d) (N := %d) (z₀ := %d) (c := Number.cl%d) (r := Number.L%d) (by norm_num)
    (by norm_num) (by norm_num) Number.ch%d (SquareRootGrowth.Cert.jz_sound _ Number.top) Number.low%d Number.gd%d ?_ ?_
  · change 0 < SquareRootGrowth.Cert.eM Number.L%d
    rw [Number.eM%d]; norm_num
  · change 4 * (SquareRootGrowth.Cert.eK Number.L%d / _) < _ * SquareRootGrowth.Cert.eM Number.L%d
    rw [Number.eM%d]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right Number.eK%d (by positivity)) (by
      norm_num)) ?_
    norm_num

end HalfStrip
""" % (UB, l, N, Z[0], n, n - 1, n, n, n, n, n, n, n, n, n)
    write("Number.lean", s)

if __name__ == "__main__": main()
