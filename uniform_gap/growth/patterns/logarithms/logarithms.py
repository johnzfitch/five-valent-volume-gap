"""Numbers for the paper "Logarithms at the Physical Boundary".

An independent test of the solutions that jets.py computes, and the numbers of Section 8. The integral equation is
tested here with elliptic integrals and Gauss quadrature, in floating point, without any of the recurrences that
jets.py uses. Needs numpy, scipy, mpmath and python-flint. Run: python logarithms.py > logarithms.txt (about ten minutes)
"""
import math, runpy, sys
from pathlib import Path
import mpmath as mp
import numpy as np
from flint import arb, arb_mat, arb_series, ctx
from scipy.special import ellipe, ellipkm1

GX, GW = np.polynomial.legendre.leggauss(200)
U, DU = (GX + 1) / 2, GW / 2


def legendre(n, q1):
    """p(q) = P_(n-1/2)(1 - 2q) for q = 1 - q1, from elliptic integrals and the recurrence in the degree"""
    q = 1 - q1
    K, E = ellipkm1(q1), ellipe(q)
    a, b = 2 / np.pi * K, 2 / np.pi * (2 * E - K)
    for k in range(1, n):
        a, b = b, (2 * k * (1 - 2 * q) * b - (k - 0.5) * a) / (k + 0.5)
    return b


def kernel(n, x, t):
    """the mean of p((1 - t^2) / (1 + x^2 t^2 W))"""
    cut, tot = math.atan(1 / (x * t)), 0.0
    for lo, hi in ((0, cut), (cut, np.pi / 2)):
        g, dg = U * U * (3 - 2 * U), 6 * U * (1 - U)
        v = (x * t * np.tan(lo + (hi - lo) * g)) ** 2
        tot += np.sum((hi - lo) * dg * DU * legendre(n, (t * t + v) / (1 + v)))
    return tot * 2 / np.pi


def transform(n, f, x):
    """T f(x), and the same integral with absolute values"""
    t, dt = U ** 4, 4 * U ** 3 * DU
    v = np.array([f(x * s) * kernel(n, x, s) for s in t])
    return np.sum(dt * v), np.sum(dt * np.abs(v))


def solutions(n, N):
    """the coefficients of jets.py in powers of y = x/(1+x) and log x, without the error bound"""
    keep = sys.argv
    sys.argv = ["jets.py", str(n), str(N)]
    g = runpy.run_path(str(Path(__file__).with_name("jets.py")), run_name="library")
    sys.argv = keep
    E = g["euler"](g["frob"]())
    ctx.prec = 1200
    return lambda x, i: g["values"](E, x, i)


# ------------------------------------------------------------------------------------------------ the action on powers
mp.mp.dps = 30
print("Section 3: T on a power, by quadrature and by (3.1)")
worst = 0
for n in range(1, 6):
    nu = mp.mpf(n) - mp.mpf(1) / 2
    A = nu * (nu + 1)
    M0 = lambda l: mp.gamma((l + 1) / 2) ** 2 * mp.rgamma((l + 1) / 2 - nu) * mp.rgamma((l + 1) / 2 + nu + 1) / 2

    def M(j, l):
        b = (mp.mpf(l) + j + 1) / 2
        return -(-1) ** j * A / (2 * b * (b + 1)) * mp.hyp3f2(1 - nu, nu + 2, 1 + mp.mpf(j) / 2, 2, b + 2, 1)
    for l in (0.5, 1, 2, 3.5):
        x = 0.05
        want = M0(mp.mpf(l)) + sum(M(j, l) * mp.mpf(x) ** j for j in range(1, 11))
        worst = max(worst, abs(float(want) - transform(n, lambda s: s ** l, x)[0] / x ** l))
    sq = lambda l: M(1, l)
    G1 = mp.sqrt(mp.pi) / (mp.gamma((3 + nu) / 2) * mp.gamma(1 - nu / 2))
    assert abs(M(1, 0) - A / 4 * G1 ** 2) < 1e-25
    assert all(M(1, l) > 0 for l in range(0, 12)) and all(abs(M(2, 2 * i)) < 1e-25 for i in range(n - 1))
    first = -M(1, 0) / M0(mp.mpf(1))
    assert abs(first + (-1) ** (n - 1) * A ** 2 * mp.pi * G1 ** 2 / 2) < 1e-22
    assert abs(first - (-1) ** n * A ** 2 / 4 * (mp.gamma(nu / 2) / mp.gamma((nu + 3) / 2)) ** 2) < 1e-22
    dM0 = lambda l: mp.diff(M0, l)
    beta = [M(1, 2 * i) * M(1, 2 * i + 1) / (M0(mp.mpf(2 * i + 1)) * dM0(mp.mpf(2 * i + 2))) for i in range(n - 1)]
    assert all(b < 0 for b in beta)
    print(f"   n = {n}: coefficient of x in f_0 {mp.nstr(first, 12)}; beta_i", *(mp.nstr(b, 10) for b in beta))
lem = mp.gamma(mp.mpf(1) / 4) ** 2 / (2 * mp.sqrt(2 * mp.pi))
print("   largest difference", f"{worst:.1e}", "; lemniscate constant", mp.nstr(lem, 12), " its square over pi", mp.nstr(lem ** 2 / mp.pi, 12))

# ------------------------------------------------------------------------------------------------ the equation
print("Test of T f = 0 by quadrature: largest |T f| / T|f| over the n solutions")
for n, N in ((1, 120), (2, 120), (3, 160), (4, 240)):
    f = solutions(n, N)
    res = []
    for x in (0.1, 0.45, 0.8, 1.0):
        r = [transform(n, lambda s: float(f(arb(float(s)), i).mid()), x) for i in range(n)]
        res.append(max(abs(a) / b for a, b in r))
    print(f"   n = {n}:", *(f"x = {x}: {r:.1e}" for x, r in zip((0.1, 0.45, 0.8, 1.0), res)))

# ------------------------------------------------------------------------------------------------ the determinants
print("Section 8: C_n(x) = W_n(x) (1+x)^(2n^2) / (2^(n(n-1)/2) x^(n(n-1)))")
XS = (0.1, 0.25, 0.5, 0.75, 1.0)
C = {}
for n, N in ((1, 200), (2, 220), (3, 260), (4, 320), (5, 400), (6, 460), (7, 520), (8, 600), (9, 680)):
    f = solutions(n, N)
    row = []
    for x in XS:
        x = arb(x)
        s = arb_series([x, 1])
        J = arb_mat([[f(s, i)[j] * x ** j for j in range(n)] for i in range(n)])
        row.append(float((J.det() * (1 + x) ** (2 * n * n) / x ** (n * (n - 1)) / 2 ** (n * (n - 1) // 2)).mid()))
    C[n] = row
    print(f"   n = {n}:", *(f"{v:.6f}" for v in row), flush=True)
for k, x in enumerate(XS):
    print(f"   x = {x}: -log(C_(n+1)/C_(n-1)) / log((n+1)/(n-1)):", *(f"{-math.log(C[n + 1][k] / C[n - 1][k]) / math.log((n + 1) / (n - 1)):.3f}" for n in range(2, 9)))

# ------------------------------------------------------------------------------------------------ beyond the boundary
print("Section 7: the two sides of the sum rule for n = 1. The equation f = K f is solved for x up to exp(12)")


def kappa(x, t):
    """the kernel of K for n = 1, for an array t; trapezoidal rule in log(tan(theta))"""
    gap = 0.15
    tan = np.exp(np.arange(-math.log(x) - 20, 20, gap))
    dens = 2 / np.pi * tan / (1 + tan * tan) / (1 + (x * tan) ** 2) * gap
    v = (x * t[:, None] * tan[None, :]) ** 2
    q1, q = (t[:, None] ** 2 + v) / (1 + v), (1 - t[:, None] ** 2) / (1 + v)
    K, E = ellipkm1(q1), ellipe(q)
    with np.errstate(all="ignore"):
        H = -q1 / 0.75 * 2 / np.pi * ((E - K) / q - (E - q1 * K) / (2 * q * q1))
    return 1.5 * np.where(q < 1e-3, 1 - 0.375 * q - 0.078125 * q * q, H) @ dens


f = solutions(1, 200)
step = 0.02
r = np.arange(-14, 12 + step / 2, step)
w, F = np.exp(r), np.zeros(len(r))
start = np.searchsorted(r, -0.5)
for k in range(len(r)):
    if k < start:
        F[k] = float(f(arb(float(w[k])), 0).mid())
        continue
    t = w[:k + 1] / w[k]
    ka = kappa(w[k], np.minimum(t, 1 - 1e-15)) * t * step
    F[k] = np.dot(ka[:-1], F[:k]) / (1 - ka[-1] / 2)
integral = np.sum(F * w) * step - (F[0] * w[0] + F[-1] * w[-1]) * step / 2 + F[0] * w[0] + F[-1] * w[-1]
print(f"   x^2 f(x) at x = exp(12): {w[-1] ** 2 * F[-1]:.5f}; (2/pi) times the integral: {2 / np.pi * integral:.5f}")

# ------------------------------------------------------------------------------------------------ the curves of Figure 1
VEC = {3: [1, -2183, 8381173], 4: [100000, -327280597, 10004745900000, -409560906000000000],
       5: [10 ** 13, -11262861460973897, 2075687499312833200000, -2472085245305008400000000000, 1609509229444014700000000000000000]}
print("Figure 1: zeros in s of the three certified combinations, and the largest value between them")
for n, N in ((3, 260), (4, 320), (5, 400)):
    f = solutions(n, N)
    a = VEC[n]
    h = lambda s: float(((1 - arb(math.tanh(s)) ** 2) * sum(arb(c) * f(arb(math.tanh(s)), i) for i, c in enumerate(a)) / a[0]).mid())
    S = np.linspace(0.003, 3.4, 681)
    H = np.array([h(s) for s in S])
    zero = []
    for i in range(len(S) - 1):
        if H[i] * H[i + 1] < 0:
            lo, hi = S[i], S[i + 1]
            for _ in range(40):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if h(lo) * h(mid) > 0 else (lo, mid)
            zero.append(lo)
    ends = [0] + zero + [9]
    print(f"   n = {n}: zeros", *(f"{z:.4f}" for z in zero), "; sizes", *(f"{np.max(np.abs(H[(S > p) & (S < q)])):.3g}" for p, q in zip(ends, ends[1:])))
    if len(sys.argv) > 1:
        Path(sys.argv[1] + f"/curve{n}.txt").write_text(" ".join(f"({s:.4g},{math.asinh(20 * v) / math.log(10):.4g})" for s, v in zip(S[::4], H[::4])))
