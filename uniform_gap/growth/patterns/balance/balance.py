"""Tests for the paper "Two Products Balance at Most Once".

Run: python -I -B balance.py > balance.txt
It needs NumPy, SciPy, SymPy and mpmath and takes about two minutes.

Notation: U, V, U', V' are independent gamma variables with the shapes (u, v; u', v'), and
S(m) = E sgn(X)|X|^m with X = UV - U'V'. For odd m this is the moment D_m. A shift z adds z to u, v
and subtracts z from u', v'.
"""
import random
from fractions import Fraction as Fr
from itertools import combinations_with_replacement as cwr
from math import comb, factorial, lgamma, log, prod

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.special import roots_genlaguerre

random.seed(20270101)


def rise(x, n):
    return prod((x + i for i in range(n)), start=Fr(1))


def D(m, q, z=0):
    """The moment (1.2) with the shapes shifted by z, exact."""
    u, v, p, r = q
    return sum((-1) ** j * comb(m, j) * rise(u + z, m - j) * rise(v + z, m - j) * rise(p - z, j) * rise(r - z, j)
               for j in range(m + 1))


def shape(lo=1, hi=40, den=7):
    return Fr(random.randint(lo, hi), random.randint(1, den))


# ------------------------------------------------------------------ the polynomial
print("The moments as polynomials in the shift z, exact numbers")
n = 0
for _ in range(60):
    q, z = [shape() for _ in range(4)], Fr(random.randint(-30, 30), 7)
    u, v, p, r = q
    s = sum(q)
    L, x1 = (p + r - u - v) / 4, (p * r - u * v) / s
    H = [D(m, q, z) / prod((m + s - 1 + i for i in range(m)), start=Fr(1)) for m in range(10)]
    for m in range(10):
        series = sum(rise(Fr(-m), i) * rise(m + s - 1, i) * rise(u + z, i) / (rise(u + p, i) * rise(u + r, i) * factorial(i))
                     for i in range(m + 1))
        assert D(m, q, z) == (-1) ** m * rise(u + p, m) * rise(u + r, m) * series
    assert H[1] == z - x1
    for j in range(1, 9):
        al = (u + p) * (u + r) / s if j == 1 else \
            (j + s - 2) * (j - 1 + u + p) * (j - 1 + u + r) / ((2 * j + s - 3) * (2 * j + s - 2))
        be = j * (j + v + p - 1) * (j + v + r - 1) / ((2 * j + s - 2) * (2 * j + s - 1))
        de = L + (x1 - L) * s * (s - 2) / ((2 * j + s) * (2 * j + s - 2))
        assert H[j + 1] == (z - de) * H[j] + al * be * H[j - 1]
        n += 1
print(f"   60 random quartets: the hypergeometric series for m <= 9 and {n} cases of the recurrence")

b, d, J, z = sp.symbols("b d J z")
for g in range(1, 7):
    G = b * (b + 1) + d * (d + 1) - J * (J + 1)
    lo, hi = sp.Integer(0), sp.Integer(1)
    for k in range(1, g + 1):
        t = d + k
        diag = G - 2 * t ** 2 + z * (t + b + J + 1)
        lo, hi = hi, sp.expand(diag * hi - (t + b) * (t + d) * (t - 1 - b - z) * (t - 1 - d) * lo)
    sh = [b + d - J + 1 + z, b - d - g + z, J + 1 - z, J - b + d + 1 - z]
    R = lambda x, n: sp.prod([x + i for i in range(n)])
    mom = sum((-1) ** i * sp.binomial(g, i) * R(sh[0], g - i) * R(sh[1], g - i) * R(sh[2], i) * R(sh[3], i)
              for i in range(g + 1))
    assert sp.expand(hi - mom) == 0
print("   the determinant with the parameter z: identity of polynomials in b, d, J, z for g <= 6")

# ------------------------------------------------------------------ odd moments, all shapes
print("Odd moments, arbitrary positive shapes, exact signs")


def enclose(m, q, steps=40):
    """Rational numbers lo < xi_m < hi with opposite signs of the odd moment."""
    lo, hi = -min(q[0], q[1]), min(q[2], q[3])
    for _ in range(steps):
        mid = (lo + hi) / 2
        mid = Fr(round(mid * 2 ** 46), 2 ** 46) if hi - lo > Fr(1, 2 ** 30) else mid
        if D(m, q, mid) > 0:
            hi = mid
        else:
            lo = mid
    return lo, hi


n = small = 0
while n < 150:
    q = [shape(1, 30, 9) for _ in range(4)] if n % 2 else [Fr(random.randint(1, 20), 20) for _ in range(4)]
    u, v, p, r = q
    L, x1 = (p + r - u - v) / 4, (p * r - u * v) / sum(q)
    if L == x1:
        continue
    way = 1 if x1 < L else -1
    for m in range(1, 14, 2):
        lo, hi = enclose(m, q)
        far = hi if way == 1 else lo
        assert way * D(m + 2, q, far) < 0                    # xi_{m+2} lies beyond xi_m
        if -min(u, v) < L < min(p, r):
            assert way * D(m, q, L) > 0                      # xi_m does not reach L
    n += 1
    small += sum(q) <= 2
print(f"   {n} random quartets, {small} of them with a sum at most two: the zeros for m = 1, 3, ..., 15 move strictly towards L")

# ------------------------------------------------------------------ integer shapes: everything exact
print("Integer shapes: the function P is a polynomial")


def poly(a, d):
    """Coefficients of F_{a,d}(t)."""
    return [comb(a - 1, i) * factorial(a + d - 2 - i) for i in range(a)]


def mul(x, y):
    out = [0] * (len(x) + len(y) - 1)
    for i, c in enumerate(x):
        for j, e in enumerate(y):
            out[i + j] += c * e
    return out


def P(q):
    u, v, p, r = q
    x, y = mul(poly(u, r), poly(v, p)), mul(poly(r, u), poly(p, v))
    k = max(len(x), len(y))
    return [(x[i] if i < len(x) else 0) - (y[i] if i < len(y) else 0) for i in range(k)]


def flips(c):
    c = [x for x in c if x]
    return sum((x > 0) != (y > 0) for x, y in zip(c, c[1:]))


def quartets(N):
    pairs = list(cwr(range(1, N + 1), 2))
    for i, x in enumerate(pairs):
        for y in pairs[i + 1:]:
            yield x[1], x[0], y[1], y[0]


t = sp.symbols("t")
n = one = sturm = 0
for q in quartets(12):
    c = P(q)
    f = flips(c)
    if f > 1:
        sturm += 1
        f = sp.Poly(c[::-1], t).count_roots(0, None)
    assert f <= 1
    if sum(q[:2]) == sum(q[2:]):
        assert f == 0
    n, one = n + 1, one + f
print(f"   all {n} pairs of different pairs with shapes <= 12: P has at most one positive zero, and {one} times exactly one;"
      f" {sturm} cases needed Sturm's theorem")

fac = [factorial(i) for i in range(200)]
zeros = []
n = 0
for q in quartets(16):
    c = P(q)
    s = [sum(x * fac[m + i] for i, x in enumerate(c) if x) for m in range(41)]
    sg = [(x > 0) - (x < 0) for x in s]
    zeros += [(m, q) for m in range(2, 41) if sg[m] == 0]
    assert flips(sg) <= 1 and sg.count(0) <= 1
    if 0 in sg and 0 < sg.index(0) < 40:
        assert sg[sg.index(0) - 1] == -sg[sg.index(0) + 1]
    n += 1
print(f"   shapes <= 16, {n} quartets, exact signed moments for m = 0, ..., 40: at most one zero and one change of sign")
good = [q for m, q in zeros if q[2:] == (q[0] - 2, q[1] + 1)]
print(f"   {len(zeros)} of them have a zero among m = 2, ..., 40, and {len(good)} of these are (u, v; u - 2, v + 1)")
print("   zeros with m >= 2:", "; ".join(f"m={m} {q[:2]},{q[2:]}" for m, q in sorted(zeros)))

n = 0
for u in range(3, 25):
    for v in range(1, 16):
        c = P((u, v, u - 2, v + 1))
        for m in range(31):
            x = sum(e * fac[m + i] for i, e in enumerate(c))
            y = m * v - (u * u - (v + 3) * u - 2 * v * v + v + 2)
            assert (x > 0) - (x < 0) == (y > 0) - (y < 0)
            n += 1
print(f"   the explicit case: {n} exact signs agree with the linear function of m")

# ------------------------------------------------------------------ the integral formula and the inequalities
print("The integral formula and the inequalities of Sections 4 to 6, 20 digits")
mp.mp.dps = 20


def F(a, d, t):
    return mp.gamma(d) * mp.mpf(t) ** (a + d - 1) * mp.hyperu(d, a + d, t)


def real_shape(lo, hi):
    return mp.mpf(10) ** random.uniform(lo, hi)


def const(q, m):
    u, v, p, r = q
    return mp.gamma(u + p + m) * mp.gamma(v + r + m) / mp.fprod([mp.gamma(x) for x in q]) / mp.gamma(sum(q) + m - 1)


worst = 0
for _ in range(12):
    q = [real_shape(-.5, .8) for _ in range(4)]
    for m in (1, 3):
        val = const(q, m) * mp.quad(lambda t: t ** m * mp.exp(-t) * (F(q[0], q[3], t) * F(q[1], q[2], t) - F(q[3], q[0], t) * F(q[2], q[1], t)),
                                    [0, .1, 1, 4, 12, 40, 120])
        ex = sum((-1) ** j * mp.binomial(m, j) * mp.rf(q[0], m - j) * mp.rf(q[1], m - j) * mp.rf(q[2], j) * mp.rf(q[3], j) for j in range(m + 1))
        size = mp.rf(q[0], m) * mp.rf(q[1], m) + mp.rf(q[2], m) * mp.rf(q[3], m)
        worst = max(worst, abs(val - ex) / size)
print(f"   formula against the finite sum for m = 1, 3: 24 cases, error below {mp.nstr(worst, 2)}")


def data(a, d, t):
    """K, R, DR, w for the pair (a, d) at t, from U and its contiguous function."""
    fp, fm = F(a, d, t), F(d, a, t)
    gp = (a - 1) * mp.gamma(d) * mp.mpf(t) ** (a + d - 2) * mp.hyperu(d, a + d - 1, t) / fp
    gm = (d - 1) * mp.gamma(a) * mp.mpf(t) ** (a + d - 2) * mp.hyperu(a, a + d - 1, t) / fm
    K = t * (gp - gm)
    Rr = t + a + d - 2 - t * (gp + gm)
    Z = Rr + 1
    return K, Rr, (Z * Z + K * K - t * t) / 2 - (a + d - 1) ** 2 / 2, (a - d) * t / K - Rr


grid = [mp.mpf(10) ** (mp.mpf(k) / 3) for k in range(-9, 8)]
n = 0
least = mp.inf
for _ in range(60):
    d0 = 1 + real_shape(-2, 1)
    a0 = d0 + real_shape(-1, 1)
    for x in grid:
        K, Rr, DR, w = data(a0, d0, x)
        assert 0 < K < x and 0 < w < 1 and 0 < DR <= Rr * (1 + mp.mpf(10) ** -12)
        gap = DR - w * (2 * w - 1)
        assert gap > 0
        least = min(least, gap / (DR + 1e-9))
        n += 1
print(f"   one pair of shapes >= 1: {n} points, all inequalities of the two lemmas hold")
for lo, hi, text in ((0, 1.2, "all >= 1"), (-1.3, 0, "all < 1"), (-1.3, 1.2, "mixed")):
    most = cross = 0
    for _ in range(120):
        q = [real_shape(lo, hi) for _ in range(4)]
        s = [mp.sign(F(q[0], q[3], x) * F(q[1], q[2], x) - F(q[3], q[0], x) * F(q[2], q[1], x))
             for x in [mp.mpf(10) ** (mp.mpf(k) / 4) for k in range(-16, 13)]]
        f = sum(x != y for x, y in zip(s, s[1:]))
        most, cross = max(most, f), cross + (f > 0)
    print(f"   120 random quartets, shapes {text}: P changes its sign at most {most} time, and it does so in {cross} cases")



def logrho(a, d, t):
    return mp.log(mp.gamma(d) * mp.hyperu(d, a + d, t)) - mp.log(mp.gamma(a) * mp.hyperu(a, a + d, t))


mp.mp.dps = 30
most = cross = 0
for _ in range(700):
    d2 = mp.mpf(10) ** random.uniform(-2, .3)
    d1, k2 = d2 * mp.mpf(10) ** random.uniform(.01, 1.5), mp.mpf(10) ** random.uniform(-2, 1)
    k1 = k2 * (1 + mp.mpf(10) ** random.uniform(-3, .5))
    s = [logrho(d1 + k1, d1, x) > logrho(d2 + k2, d2, x) for x in [mp.mpf(10) ** (mp.mpf(k) / 4) for k in range(-24, 11)]]
    f = sum(x != y for x, y in zip(s, s[1:]))
    assert not (f == 1 and s[0])
    most, cross = max(most, f), cross + (f > 0)
mp.mp.dps = 20
print(f"   700 pairs of ratios with shapes from 0.01 on, near the case of equal differences: at most {most} crossing, and {cross} times one")

# ------------------------------------------------------------------ the moving zero for real exponents
print("The moving zero")


def fnum(a, d, ts):
    x, w = roots_genlaguerre(60, d - 1)
    return ((x[None, :] + ts[:, None]) ** (a - 1)) @ w


def signed(m, q):
    """A positive multiple of S(m) for real m, by Gauss quadrature; shapes not near zero."""
    ts, w = roots_genlaguerre(60, m)
    u, v, p, r = (float(x) for x in q)
    x, y = fnum(u, r, ts) * fnum(v, p, ts), fnum(r, u, ts) * fnum(p, v, ts)
    return float(np.dot(w, x - y) / np.dot(w, x + y))


def xi(m, q):
    u, v, p, r = (float(x) for x in q)
    lo, hi = -min(u, v) + .02, min(p, r) - .02
    for _ in range(44):
        mid = (lo + hi) / 2
        if signed(m, (u + mid, v + mid, p - mid, r - mid)) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


for q in ((9, 3, 12, 2), (22, 5, 19, 6)):
    u, v, p, r = q
    x1, L = Fr(p * r - u * v, sum(q)), Fr(p + r - u - v, 4)
    row = [xi(m, q) for m in (1, 1.5, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 24)]
    assert abs(row[0] - x1) < 1e-7 and (all(x < y for x, y in zip(row, row[1:])) or all(x > y for x, y in zip(row, row[1:])))
    print(f"   {q[:2]},{q[2:]}: first zero {x1}, limit {L}; m = 1, 3/2, 2, ..., 9, 12, 16, 24:", " ".join(f"{x:.4f}" for x in row))


def big(m, q):
    """The zero for large m: only the first and the last terms of the finite sum matter."""
    u, v, p, r = (float(x) for x in q)
    lo, hi = -min(u, v) + 1e-15, min(p, r) - 1e-15

    def val(z):
        def term(j):
            a = (lgamma(u + z + m - j) - lgamma(u + z) + lgamma(v + z + m - j) - lgamma(v + z) + lgamma(p - z + j) - lgamma(p - z)
                 + lgamma(r - z + j) - lgamma(r - z) + lgamma(m + 1) - lgamma(j + 1) - lgamma(m - j + 1))
            return a
        idx = list(range(0, 40)) + list(range(m - 39, m + 1))
        a = [term(j) for j in idx]
        top = max(a)
        return sum((-1) ** j * np.exp(x - top) for j, x in zip(idx, a))

    for _ in range(60):
        mid = (lo + hi) / 2
        if val(mid) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


worst = 0
for _ in range(40):
    u, v = random.uniform(5, 12), random.uniform(.6, 3)
    m = (u * u - (v + 3) * u - 2 * v * v + v + 2) / v
    if 0 < m < 40:
        worst = max(worst, abs(signed(m, (u, v, u - 2, v + 1))))
print(f"   the explicit case for random real shapes: relative size of the signed moment at the predicted exponent below {worst:.0e}")

print("   the limit, for odd m near 10^2, 10^3, 10^4, 10^6")
for q in ((9, 3, 12, 2), (6, 1, 1, 1), (5, 1, 1, 1)):
    u, v, p, r = q
    L, l = (p + r - u - v) / 4, -min(u, v)
    out = []
    for m in (101, 1001, 10001, 1000001):
        x = big(m, q)
        if L > l:
            lg = lgamma(p - L) + lgamma(r - L) - lgamma(u + L) - lgamma(v + L)
            out.append((L - x) * 4 * log(m) / lg)
        else:
            h = np.exp(lgamma(p - l) + lgamma(r - l) - lgamma(max(u, v) + l))
            out.append((x - l) * h * m ** (4 * (l - L)) if L < l else
                       4 * (x - l) * log(m) + log(4 * (x - l) * log(m)) - log(4 * log(m) / h))
    what = "(L - xi) 4 log m / log G(L) -> 1" if L > l else "(xi - l) h m^(4(l-L)) -> 1" if L < l else "w + log w - log(4 log m / h) -> 0"
    print(f"      {q}: {what}:", " ".join(f"{x:.4f}" for x in out))

print("The irregular zeros of One State Too Many: signs of the odd moments below and above the degree g")
H = Fr(1, 2)
for g, q in ((7, (9, 3, 12, 2)), (37, (65, 16, 68, 15)), (61, (121, 28, 118, 29)), (3, (34, 4, 16, 9)), (3, (44, 1, 10, 6)),
             (3, (49, H, 17 * H, 5)), (3, (110, 14, 49, 32)), (3, (152, 2, 22, 17)), (3, (204, 6, 41, 32))):
    sg = [D(m, [Fr(x) for x in q]) for m in range(1, g + 12, 2)]
    sg = [(x > 0) - (x < 0) for x in sg]
    k = (g - 1) // 2
    assert sg[k] == 0 and len(set(sg[:k])) == 1 and len(set(sg[k + 1:])) == 1 and sg[0] == -sg[-1]
    print(f"   g = {g}, shapes {tuple(str(x) for x in q)}: {'+' if sg[0] > 0 else '-'} 0 {'+' if sg[-1] > 0 else '-'}")
