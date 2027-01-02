"""Identities and tests for the paper "Two Products at Every Shape".

python -I -B shapes.py > shapes.txt        about five minutes

The proof of Proposition 9.1 uses the part "counterexample", which is done with exact fractions. The identities are
checked symbolically. The rest is a test with mpmath. Needs SymPy and mpmath.
"""
import random
from fractions import Fraction as Fr

import mpmath as mp
import sympy as sp


def identities():
    t, Z, K, k, s, b = sp.symbols("t Z K k sigma b")
    half = sp.Rational(1, 2)
    zero = lambda e: sp.simplify(sp.together(e)) == 0
    DK, DZ = Z * K - k * t, (Z ** 2 + K ** 2 - t ** 2 - s ** 2) / 2
    D = lambda f: sp.diff(f, Z) * DZ + sp.diff(f, K) * DK + sp.diff(f, t) * t
    A, B = (Z - K) / 2, (Z + K) / 2
    assert zero(D(A) - (A ** 2 - (t ** 2 + s ** 2) / 4 + k * t / 2)) and zero(D(B) - (B ** 2 - (t ** 2 + s ** 2) / 4 - k * t / 2))
    V = t / K
    w = 1 - Z + k * V
    P, r = DZ, K ** 2 * (1 - w) - t ** 2
    y, E, G = V * (Z - w) + b * V ** 2, 2 * P - w * (2 * w - 1), 2 * P - w * (2 * Z - 1)
    assert zero(D(V) - w * V) and zero(D(P) - Z * P - r) and zero(D(w) - (Z + w - 1) * w + P)
    assert zero(D(y) - V * E - 2 * b * w * V ** 2) and zero(D(y) - V * G - 2 * w * y)
    W, Q, R = sp.symbols("w Pi r")
    dQ, dW = Z * Q + R, (Z + W - 1) * W - Q
    dE = dQ - (4 * W - 1) * dW / 2
    dG = dQ - (2 * Z - 1) * dW / 2 - W * Q
    assert sp.expand(dE.subs(Q, W * (W - half)) + W * ((W - half) ** 2 + W * (Z - W)) - R) == 0
    assert sp.expand(dG.subs(Q, W * (Z - half)) - W * (Z - half) * (Z - 2 * W + half) - R) == 0
    Z1, Z2, K1, K2, k1, k2, s1, s2 = sp.symbols("Z1 Z2 K1 K2 k1 k2 sigma1 sigma2")
    d = lambda Z, K, k, s: (Z * K - k * t, (Z ** 2 + K ** 2 - t ** 2 - s ** 2) / 2)
    (K1_, Z1_), (K2_, Z2_) = d(Z1, K1, k1, s1), d(Z2, K2, k2, s2)
    b, chi, ze, ep = (k1 - k2) / 2, (K1 - K2) / 2, (Z2 - Z1) / 2, (s1 - s2) / 2
    H = (Z1 + Z2 + s1 + s2) / 2
    chi_, H_ = (K1_ - K2_) / 2, (Z1_ + Z2_) / 2
    left = 2 * chi * (H ** 2 - chi ** 2) + 2 * chi * H_ - 2 * H * chi_
    assert sp.expand(left - chi * ((H + ze) ** 2 - t ** 2 - ep ** 2 + K1 * K2) - 2 * H * (b * t + K2 * ze)) == 0
    B1, B2, V2 = (Z1 + K1) / 2, (Z2 + K2) / 2, t / K2
    w2, c, q = 1 - Z2 + k2 * V2, (s1 ** 2 - s2 ** 2) / (4 * b), (B1 - B2) / b
    q_, V2_ = ((Z1_ + K1_) / 2 - (Z2_ + K2_) / 2) / b, w2 * V2
    assert zero(q_ - V2_ - ((B1 + B2 + b * V2) * (q - V2) + V2 * (Z2 - w2) + b * V2 ** 2 - c))
    assert zero(K1_ - K2_ - (Z1 - K2) * (K1 - K2) - 2 * b * K2 * (q - V2))
    print("Identities: (4.2), (4.3), (4.12), (4.13), the two derivatives in Lemma 4.2, (5.4), (5.5) and (5.6) hold")


def f(a, d, t):
    return mp.gamma(d) * mp.mpf(t) ** (a + d - 1) * mp.hyperu(d, a + d, t)


def means():
    mp.mp.dps = 25
    worst = 0
    for a, d in ((2.3, 1.4), (0.8, 0.3), (1.7, 0.4), (5, 1)):
        a, d = mp.mpf(a), mp.mpf(d)
        k, s = a - d, a + d - 1
        for t in (0.3, 2, 9):
            t = mp.mpf(t)
            lp, lm = (lambda x: mp.log(f(a, d, x))), (lambda x: mp.log(f(d, a, x)))
            K = t * (mp.diff(lp, t) - mp.diff(lm, t))
            Z = t + s - t * (mp.diff(lp, t) + mp.diff(lm, t))

            def mean(A, D, g):
                h = lambda x, e: 0 if x == 0 else D ** -1 * mp.exp(-x ** (1 / D)) * (x ** (1 / D) + t) ** (A - 1) * e(x ** (1 / D))
                cut = [0, 1, mp.mpf(5) ** D, mp.mpf(20) ** D, mp.mpf(60) ** D]
                return mp.quad(lambda x: h(x, g), cut) / mp.quad(lambda x: h(x, lambda y: 1), cut)
            rho = lambda x: x / (x + t)
            worst = max(worst, abs(Z - K - (t + s + 2 * (1 - a) * (1 - mean(a, d, rho)))), abs(Z - K - (t - s + 2 * mean(a, d, lambda x: x))),
                        abs(Z + K - (t + 1 + k + 2 * (d - 1) * mean(d, a, rho))), abs(Z - (t + 1 + (a - 1) * mean(a, d, rho) + (d - 1) * mean(d, a, rho))))
    print("   the mean values (4.7) to (4.9) in 12 cases, largest error", mp.nstr(worst, 2))


def series(a, b, c, d, e):
    """3F2(a, b, c; d, e; 1). The rest after n terms is n^(-x) times a series in 1/n, and it is removed by extrapolation"""
    x = d + e - a - b - c
    sums, total, term, n, stop = [], mp.mpf(0), mp.mpf(1), 0, 16
    while len(sums) < 9:
        while n < stop:
            total += term
            term *= (a + n) * (b + n) * (c + n) / ((d + n) * (e + n) * (n + 1))
            n += 1
        sums.append(total)
        stop *= 2
    for r in range(8):
        f = mp.mpf(2) ** (x + r)
        sums = [(f * y - z) / (f - 1) for z, y in zip(sums, sums[1:])]
    return sums[0]


def parts(u, v, u1, v1, m):
    """S_m^+ and S_m^- up to the same factor"""
    a, b, c, d = u, v, u1, v1
    plus = mp.beta(c, m + 1) * mp.beta(a + c + m, d) * series(1 - b, c, a + c + m, c + m + 1, a + c + d + m)
    minus = mp.beta(a, m + 1) * mp.beta(a + c + m, b) * series(1 - d, a, a + c + m, a + m + 1, a + b + c + m)
    return plus, minus


def ratio(q, m):
    x, y = parts(*q, m)
    return x / y


def crossings(wanted=200):
    mp.mp.dps = 15
    random.seed(4)
    n = cross = negative = turning = 0
    most = most_turn = 0
    below = True
    while n < wanted:
        u, v, u1, v1 = [mp.mpf(10) ** random.uniform(-1.6, .8) for _ in range(4)]
        u, v, u1, v1 = max(u, v), min(u, v), max(u1, v1), min(u1, v1)
        if not (u > u1 and v1 > v) or abs(u + v - u1 - v1) > .5 * (u + v):
            continue
        eta = min(1, v + v1)
        ms = [-eta * mp.mpf(x) for x in ("0.99", "0.8", "0.5", "0.2")] + [mp.mpf(0)] + [mp.mpf(10) ** (mp.mpf(k) / 2) for k in range(-2, 4)]
        r = [ratio((u, v, u1, v1), m) for m in ms]
        s = [x > 1 for x in r]
        changes = sum(x != y for x, y in zip(s, s[1:]))
        n += 1
        most = max(most, changes)
        cross += changes > 0
        negative += s[0] != s[4]
        if u + v > u1 + v1:
            up = [y > x for x, y in zip(r, r[1:])]
            turns = sum(x != y for x, y in zip(up, up[1:]))
            most_turn = max(most_turn, turns)
            turning += turns > 0
            if turns:
                below = below and min(r) < 1 and up[-1] and u + v + u1 + v1 > 2
    print(f"Theorems 1.1 and 1.2: {n} random nested quartets with shapes between 0.025 and 6.3, 11 exponents each")
    print(f"   at most {most} change of sign, in {cross} cases, {negative} of them at a negative exponent")
    print(f"   the ratio turns at most {most_turn} time, in {turning} cases, each time at a minimum below one and with a sum larger than two: {below}")


def sines():
    mp.mp.dps = 30
    random.seed(5)
    worst = 0
    for _ in range(20):
        q = [mp.mpf(random.uniform(.02, .45)) for _ in range(4)]
        q = [max(q[:2]), min(q[:2]), max(q[2:]), min(q[2:])]
        r = mp.sin(mp.pi * q[0]) * mp.sin(mp.pi * q[1]) / mp.sin(mp.pi * q[2]) / mp.sin(mp.pi * q[3])
        worst = max(worst, abs(ratio(q, 1 - sum(q)) / r - 1))
    print("Theorem 1.4: 20 random quartets, largest relative error", mp.nstr(worst, 2))
    for q, m in (((Fr(3, 10), Fr(1, 10), Fr(1, 6), Fr(1, 6)), Fr(4, 15)), ((Fr(1, 2), Fr(1, 6), Fr(1, 4), Fr(1, 4)), Fr(-1, 6))):
        x = ratio([mp.mpf(a.numerator) / a.denominator for a in q], mp.mpf(m.numerator) / m.denominator)
        print("   shapes", *q, " exponent", m, " ratio minus one:", mp.nstr(x - 1, 2))


def zero(q, m):
    u, v, u1, v1 = q
    g = lambda z: mp.log(ratio((u + z, v + z, u1 - z, v1 - z), m))
    lo, hi = -v, v1
    for _ in range(60):
        mid = (lo + hi) / 2
        if g(mid) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def equal_sums():
    """Proposition 6.1: the ratio for equal sums of the two pairs"""
    print("Proposition 6.1: equal sums. The ratio S+/S- at the exponents -eta/2, 0, 1, 4, 16, and its limit")
    for u, v, u1, v1 in (("7/10", "1/10", "1/2", "3/10"), ("9/10", "1/10", "3/5", "2/5"), ("3", "1", "2", "2")):
        q = [mp.mpf(Fr(x).numerator) / Fr(x).denominator for x in (u, v, u1, v1)]
        eta = min(mp.mpf(1), q[1] + q[3])
        row = [ratio(q, m) for m in (-eta / 2, mp.mpf(0), mp.mpf(1), mp.mpf(4), mp.mpf(16))]
        limit = mp.gamma(q[2]) * mp.gamma(q[3]) / mp.gamma(q[0]) / mp.gamma(q[1])
        steps = [b - a for a, b in zip(row, row[1:])]
        total = Fr(u) + Fr(v) + Fr(u1) + Fr(v1)
        assert max(row) < 1 and all(abs(x) < 1e-15 if total == 2 else (x > 0) == (total < 2) for x in steps)
        print("  ", u, v, u1, v1, " sum", total, " ", *(mp.nstr(x, 7) for x in row), "  limit", mp.nstr(limit, 7))


def motion():
    mp.mp.dps = 20
    q = [mp.mpf(3) / 10, mp.mpf(1) / 10, mp.mpf(1) / 6, mp.mpf(1) / 6]
    eta = mp.mpf(4) / 15
    print("Theorem 1.3: the zero for the shapes 3/10, 1/10, 1/6, 1/6, from 1/30 to -1/60. Pairs log10(m + eta), xi(m)")
    row = []
    for k in range(-12, 11):
        x = mp.mpf(k) / 4
        row.append((x, zero(q, mp.mpf(10) ** x - eta)))
    print("   ", " ".join(f"({float(x):.2f},{float(y):.6f})" for x, y in row))
    assert all(a[1] > b[1] for a, b in zip(row, row[1:]))
    print("    xi(4/15) =", mp.nstr(zero(q, eta), 3))
    q = [mp.mpf(3), mp.mpf(1) / 2, mp.mpf(2), mp.mpf(4) / 5]
    print("    shapes 3, 1/2, 2, 4/5 with v + v' > 1: z0 = 0.15, L =", mp.nstr((q[2] + q[3] - q[0] - q[1]) / 4, 4), " xi(m) for m + 1 = 10^-4, 10^-3, 10^-2, 1, 10, 100:",
          " ".join(mp.nstr(zero(q, mp.mpf(10) ** e - 1), 6) for e in (-4, -3, -2, 0, 1, 2)))


def counterexample():
    """signs of the kernel P of the earlier paper, with exact fractions"""
    u, v, u1, v1 = Fr(14750001, 2000000), Fr(3, 4), Fr(21, 4), Fr(1249999, 2000000)
    assert u > u1 and v > v1

    def enclose(a, d, t):
        """f_{a,d}(t) / Gamma(a+d-1)"""
        s = a + d - 1
        value, c, g = Fr(0), Fr(1), Fr(1)
        for j in range(4):
            value += c * g * t ** j
            c = c * (a - 1 - j) / (j + 1)
            g = g / (s - 1 - j)
        assert s > 4 and 0 < t <= Fr(1, 100) and a <= 9
        if a <= 5:
            error = abs(c) * t ** 4 * g
        else:
            n = 1
            for i in range(1, int(s)):
                n *= i
            assert s.denominator == 1
            error = abs(c) * t ** 4 * Fr(11, 10) * (1 / (d * n) + g)
        return value - error, value + error
    print("Proposition 9.1: the shapes", u, v, u1, v1)
    for t in (Fr(1, 1000), Fr(1, 100)):
        x, y, z, w = enclose(u, v1, t), enclose(v, u1, t), enclose(v1, u, t), enclose(u1, v, t)
        assert min(i[0] for i in (x, y, z, w)) > 0
        lo, hi = x[0] * y[0] - z[1] * w[1], x[1] * y[1] - z[0] * w[0]
        print(f"    t = {t}: P/(Gamma(7)Gamma(5)) lies between {float(lo):.3g} and {float(hi):.3g}")
        assert lo > 0 if t == Fr(1, 1000) else hi < 0


if __name__ == "__main__":
    identities()
    means()
    counterexample()
    sines()
    equal_sums()
    motion()
    crossings()
