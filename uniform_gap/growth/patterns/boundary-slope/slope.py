"""Identities and tests for the paper "The Slope of the Boundary Determinant".

python -I -B slope.py > slope.txt        about half a minute

No proof uses it, except that the identities of Section 4 are checked here symbolically, too. It reads the numbers C_n(x)
from ../logarithms/logarithms.txt. Needs SymPy and mpmath.
"""
import re
from pathlib import Path

import mpmath as mp
import sympy as sp

mp.mp.dps = 50
HALF = mp.mpf(1) / 2
G, rG = mp.gamma, mp.rgamma


def identities():
    n, j, r = sp.symbols("n j r")
    h, half = sp.Rational(1, 2), sp.Rational(1, 2)
    zero = lambda e: sp.simplify(sp.together(e)) == 0
    a, be, he, c = 2 / (n - h), (2 * n + sp.Rational(3, 2)) / n ** 2, n ** 2 / (n + sp.Rational(3, 2)) ** 2, (n + sp.Rational(3, 2)) / (n - h)
    # q_(n,j+1)/q_(n,j), q_(n+1,j)/q_(n,j), d_(n,j+1)/d_(n,j), d_(n+1,j)/d_(n,j)
    qs, qn = (j + h) * (j + 3 * h) / ((j + 1 - n) * (j + 1 + n)), (j - n) / (j + n + 1)
    ds, dn = (j + n) * (j - n - h) / (j + 1) ** 2, (j + n) / (j - n - 3 * h)
    assert zero(qn - c + a * ((j + 1 - n) * qs - (j - n)))
    assert zero(dn - he + he * be * ((j + 1) ** 2 * ds / (j - n - h) - j ** 2 / (j - n - 3 * h)))
    m = 2 * n + 1
    ws = (r + h) / (r + 1)                          # w_(r+1)/w_r
    assert zero(a / (m + r) - be / (m + 1 + r) - (a - m / n ** 2) / (m + r) - ((r + 1) * ws / (m + r + 1) - r / (m + r)) / n ** 2)
    assert zero(a - m / n ** 2 - 1 / (2 * n ** 2 * (n - h)))
    assert zero((j + 1) ** 2 / ((j + h) * (j + 3 * h)) - 1 - 1 / (4 * (j + h) * (j + 3 * h)))
    assert sp.expand(2 * (j + h) * (j + 3 * h) + (n - h) * (j - n) - (n + 1 + j) * (2 * j + 3 * h - n)) == 0
    k = sp.symbols("k")
    assert zero(k ** 2 - (k + n) * (k - n - h) - k / 2 - n * (n + h))
    print("Section 4: the recurrences in n, the summation by parts and the identity that gives (1.2) hold")


def extrapolate(sums, x):
    """the limit of partial sums at 64, 128, 256, ... whose rest after R terms is R^(-x) times a series in 1/R"""
    for k in range(len(sums) - 1):
        f = mp.mpf(2) ** (x + k)
        sums = [(f * b - a) / (f - 1) for a, b in zip(sums, sums[1:])]
    return sums[0]


def series(term, ratio, x, steps=10):
    """the sum over k >= 0 that starts with term and has the ratios ratio(k). Its rest after R terms is like R^(-x)"""
    total, k, stop, sums = mp.mpf(0), 0, 64, []
    while len(sums) < steps:
        while k < stop:
            total += term
            term *= ratio(k)
            k += 1
        sums.append(total)
        stop *= 2
    return extrapolate(sums, x)


def M(j, l, nu):
    """M_j(l) for j >= 1 as a 3F2 at one"""
    b = (mp.mpf(l) + j + 1) / 2
    top, low = (1 - nu, nu + 2, 1 + mp.mpf(j) / 2), (mp.mpf(2), b + 2)
    f = series(mp.mpf(1), lambda k: (top[0] + k) * (top[1] + k) * (top[2] + k) / ((low[0] + k) * (low[1] + k) * (k + 1)), b - mp.mpf(j) / 2)
    return -(-1) ** j * nu * (nu + 1) / (2 * b * (b + 1)) * f


def P(b, nu):
    return G(b) ** 2 * rG(b - nu) * rG(b + nu + 1)


def definition(n):
    """2n^2 - C_n'(0) from the first two coefficients of the solutions"""
    nu, total = mp.mpf(n) - HALF, mp.mpf(0)
    for i in range(n):
        V = mp.mpf(1)
        for h in range(n):
            if h != i:
                V *= mp.mpf(2 * i + 1 - 2 * h) / (2 * i - 2 * h)
        total += V * M(1, 2 * i, nu) * 2 / P(mp.mpf(i) + 1, nu)
    return total


def double_sum(n):
    """the right side of (3.2)"""
    K = 4 / mp.pi ** (3 * HALF) * (G(n + 3 * HALF) * rG(n)) ** 2
    part, c, s, k, stop, sums = mp.mpf(0), mp.mpf(1), mp.mpf(0), 0, 64, []
    inner = -G(n) * G(-n - HALF)                    # the tail of d is this times the partial sum
    q = None
    while len(sums) < 9:
        while k < stop:
            part += c
            if k >= n:
                q = G(n + HALF) * G(n + 3 * HALF) * rG(2 * n + 1) if k == n else q * (k - HALF) * (k + HALF) / ((k - n) * (k + n))
                s += q * inner * part
            c *= mp.mpf(n + k) * (k - n - HALF) / mp.mpf(k + 1) ** 2
            k += 1
        sums.append(s)
        stop *= 2
    return K * extrapolate(sums, HALF)


def difference(n):
    """D_n in (1.2)"""
    t = G(HALF) * G(n + HALF) * G(n + 3 * HALF) * rG(n + 2) ** 2
    s, r, stop, sums = mp.mpf(0), 0, 64, []
    while len(sums) < 9:
        while r < stop:
            s += t * (n + 2 * r + 3 * HALF)
            j = n + r
            t *= (r + HALF) / (r + 1) * (j + HALF) * (j + 3 * HALF) / mp.mpf(j + 2) ** 2
            r += 1
        sums.append(s)
        stop *= 2
    return (G(n + 3 * HALF) * rG(n + 1)) ** 2 / (mp.pi ** (3 * HALF) * (n - HALF) * (n + HALF) * (n + 3 * HALF)) * extrapolate(sums, HALF)


def slopes():
    lam = lambda n: mp.mpf(n) ** 2 - mp.mpf(1) / 4
    S = {n: definition(n) for n in range(1, 7)}
    print("Section 3: 2n^2 - C_n'(0) from the definition and from (3.2), largest relative error for n <= 5", mp.nstr(max(abs(double_sum(n) / S[n] - 1) for n in range(1, 6)), 2))
    assert abs(S[1] - G(mp.mpf(1) / 4) ** 4 / (8 * mp.pi ** 2)) < 1e-18
    D = {n: difference(n) for n in range(1, 64)}
    err = max(abs((S[n] / lam(n) - S[n + 1] / lam(n + 1)) / D[n] - 1) for n in range(1, 6))
    print("Section 4: the difference in n from the definition and from (1.2), largest relative error for n <= 5", mp.nstr(err, 2))
    assert all(D[n] > (1 / lam(n) - 1 / lam(n + 1)) / 2 for n in D)
    s, out = S[1] / lam(1), {}
    for n in range(1, 65):
        out[n] = 2 * n * n - lam(n) * s
        if n < 64:
            s -= D[n]
    print("Theorem 1.1: n, C_n'(0), and the first two terms of the law")
    for n in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 40, 64):
        law = HALF - mp.sqrt(n / mp.pi) * (1 + mp.mpf(3) / (16 * n))
        print(f"   {n:3d}", mp.nstr(out[n], 10), mp.nstr(law, 10), "  n^(3/2) times the difference", mp.nstr((out[n] - law) * mp.mpf(n) ** (3 * HALF), 5))


def expansion(order=5):
    """the rational coefficients of the bracket in (1.4), from the expansions of Section 5"""
    z = sp.symbols("z")                             # z = 1/n
    Q = sp.Rational
    N = order + 1

    def gamma_ratio(a):
        """Gamma(n+a)/(Gamma(n) n^a) as a series in z"""
        log = sp.Integer(0)
        for k in range(1, N + 1):                   # log Gamma(n+a) has the terms (-1)^(k+1) B_(k+1)(a) / (k (k+1) n^k)
            log += Q((-1) ** (k + 1), k * (k + 1)) * (sp.bernoulli(k + 1, a) - sp.bernoulli(k + 1, 0)) * z ** k
        return cut(sp.exp(log))
    cut = lambda e: sp.series(sp.expand(e) if not e.has(sp.exp) else e, z, 0, N + 1).removeO()
    # U_l = (pi / sqrt(n)) n^(1-l) u_l(z), from U_(l+1) = -U_l' / l
    u = {1: cut(1 / gamma_ratio(Q(1, 2)))}
    for l in range(1, N + 3):
        c = sp.Poly(u[l], z)
        u[l + 1] = sum(coef * (Q(1, 2) + l - 1 + k) / l * z ** k for (k,), coef in c.terms())
    q = sp.Poly(cut(gamma_ratio(Q(1, 2)) * gamma_ratio(Q(3, 2)) / gamma_ratio(Q(2)) ** 2), z)
    e = [q.coeff_monomial(z ** k) for k in range(N + 1)]
    # the sum in (1.2) is the sum over k of e_k (2 U_(k+1) + (3/2 - n) U_(k+2))
    total = sum(e[k] * z ** k * (2 * u[k + 1] + (Q(3, 2) * z - 1) * u[k + 2]) for k in range(N + 1))
    front = gamma_ratio(Q(3, 2)) ** 2 / gamma_ratio(Q(1)) ** 2 / ((1 - z ** 2 / 4) * (1 + Q(3, 2) * z))
    D = sp.Poly(cut(front * total), z)              # D_n = n^(-5/2) D(z) / sqrt(pi)
    a = []                                          # the sum over m >= n of D_m is n^(-3/2) (a_0 + a_1 z + ...) / sqrt(pi)
    for k in range(N):
        rest = D.coeff_monomial(z ** k)
        for i in range(k):                          # n^(-s) - (n+1)^(-s) with s = 3/2 + i
            rest += a[i] * sp.binomial(-Q(3, 2) - i, k + 1 - i)
        a.append(sp.nsimplify(rest / (Q(3, 2) + k)))
    b = sp.Poly(sp.expand((1 - z ** 2 / 4) * sum(x * z ** k for k, x in enumerate(a))), z)
    print("Theorem 1.1: the bracket in (1.4) has the coefficients", *(b.coeff_monomial(z ** k) for k in range(order)))


def moments():
    """Theorem 1.2 for n = 1: the density as a series in sqrt(t), its Laplace transform, and the recursion for f_0"""
    nu, K = HALF, 5

    def entry(b, i):
        """the coefficient of t^(b+i/2) in the integral of p'(1-v) Phi(t(1-v)) (tv)^b, for i >= 1"""
        h = mp.mpf(i) / 2
        first = -nu * (nu + 1) * G(b + 1) * G(1 + h) * rG(b + 2 + h)
        ratio = lambda k: (k + 1 - nu) * (k + nu + 2) / ((k + 1) * mp.mpf(k + 2)) * (k + 1 + h) / (k + 2 + h + b)
        return (-1) ** i * rG(h + 1) * series(first, ratio, b)
    c = [rG(3 * HALF)]
    for k in range(1, K):
        b = HALF + mp.mpf(k) / 2
        c.append(-mp.fsum(entry(HALF + mp.mpf(l) / 2, k - l) * c[l] for l in range(k)) / (b * P(b, nu)))
    f = [c[k] * G(3 * HALF + mp.mpf(k) / 2) for k in range(K)]
    F = [mp.mpf(1)]
    for l in range(1, K):
        F.append(-mp.fsum(M(j, l - j, nu) * F[l - j] for j in range(1, l + 1)) * 2 / P((mp.mpf(l) + 1) / 2, nu))
    print("Theorem 1.2 for n = 1: the first five coefficients of f_0 from the density and from the recursion, largest difference", mp.nstr(max(abs(x - y) for x, y in zip(f, F)), 2), " f_0:", *(mp.nstr(x, 9) for x in F))


def profile():
    e = lambda t: mp.exp(t * t) * mp.erfc(t)
    u = lambda t: 1 / (mp.sqrt(mp.pi) * e(t))
    c = lambda t: t * t * (1 + t * t) / 4 - 3 * t * (1 + 2 * t * t) * u(t) / 16 + t * t * u(t) ** 2 / 8
    print("(8.1): t^2 c(t) at t = 5, 10, 20, 40:", *(mp.nstr(t * t * c(mp.mpf(t)), 8) for t in (5, 10, 20, 40)))
    text = (Path(__file__).parent.parent / "logarithms" / "logarithms.txt").read_text()
    X = [mp.mpf(x) for x in ("0.1", "0.25", "0.5", "0.75", "1")]
    print("Section 8: 1000 times the relative error of (1.8), and then of (8.2), at x = 0.1, 0.25, 0.5, 0.75, 1")
    for m in re.finditer(r"n = (\d): ((?:0\.\d+ ?){5})", text):
        n, v = int(m[1]), [mp.mpf(z) for z in m[2].split()]
        first = [z / mp.sqrt((1 + x) * e(mp.sqrt(n) * x)) for z, x in zip(v, X)]
        second = [z / mp.exp(c(mp.sqrt(n) * x) / n) for z, x in zip(first, X)]
        print(f"   n = {n}:", *(f"{float(1000 * (z - 1)):.2f}" for z in first), "  ", *(f"{float(1000 * (z - 1)):.2f}" for z in second))


if __name__ == "__main__":
    identities()
    slopes()
    expansion()
    moments()
    profile()
