"""Numbers and finite computations for the paper "Extra States in Rows".

python -I -B rows.py > rows.txt             identities, certificates and lists, about one minute
python -I -B rows.py far > far.txt          all rows up to T = 2000000, about forty minutes on two cores
python -I -B rows.py search > search.txt    all zeros with p <= 1300 and g <= 61, about twenty minutes

Everything that a proof uses is done with exact integers, fractions or polynomials. Needs SymPy and python-flint,
and NumPy for the last two. Shapes are written (u, v; u', v') as in the paper, with u' = v + v' + g.
"""
import math
import sys
import time
from fractions import Fraction as Fr
from math import comb, factorial, isqrt

import sympy as sp

START = time.time()


def rise(x, k):
    r = 1
    for i in range(k):
        r *= x + i
    return r


def moment(g, u, v, u1, v1):
    """D_g, the sum (1.4)"""
    return sum((-1) ** i * comb(g, i) * rise(u, g - i) * rise(v, g - i) * rise(u1, i) * rise(v1, i) for i in range(g + 1))


def text(q):
    return "(" + ",".join(str(x) for x in q[:2]) + ";" + ",".join(str(x) for x in q[2:]) + ")"


# ------------------------------------------------------------------------------------------------ degree three
def divisors(ns):
    f = {}
    for n in ns:
        for q, e in sp.factorint(abs(n)).items():
            f[q] = f.get(q, 0) + e
    d = [1]
    for q, e in f.items():
        d = [x * q ** k for x in d for k in range(e + 1)]
    return d


def row(T):
    """the finite test for one row: number of divisors, integral triples, survivors of the first square, zeros"""
    M, a = 3 * T + 4, T * (T - 20)
    ds = divisors([4, T, T - 20, T - 4, T - 4, T + 4, T + 12])
    triples, first, zeros = 0, [], []
    for L in ds:
        x = L - a
        if x % M or x // M <= 12:
            continue
        R = x // M
        if (3 * R + T) % 4 or (3 * R + T - 24) // 4 < 2:
            continue
        p = (3 * R + T - 24) // 4
        V, m = divmod(4 * R * (R - 4) * (R - 12), L)
        if m:
            continue
        triples += 1
        y = isqrt((p + 5) ** 2 + V)
        if y * y != (p + 5) ** 2 + V:
            continue
        w = 1 + 2 * R + V
        first.append((T, R, L, p, y - p - 5, w))
        z = isqrt(w)
        k = y - p - 5                       # 2v
        c = z - k - 5                       # 2v'
        if z * z == w and k > 0 and c % 2 == 0 and 1 <= c // 2 <= p - 1:
            q = (p - c // 2, Fr(k, 2), Fr(k + c, 2) + 3, c // 2)
            assert moment(3, *q) == 0
            zeros.append((T, p, q))
    return len(ds), triples, first, zeros


def degree_three():
    p, v, w = sp.symbols("p v w")           # w is v'
    W = v * (v + p + 5)
    r = (w + 2) * (w + 3) + v * (2 * w - p)
    H = 2 * (p + 1) * (p + 6) - (3 * p + 2) * r
    R = lambda x, n: sp.prod([x + i for i in range(n)])
    D3 = sum((-1) ** i * sp.binomial(3, i) * R(p - w, 3 - i) * R(v, 3 - i) * R(v + w + 3, i) * R(w, i) for i in range(4))
    assert sp.expand(D3 - (W * H - r * (r - 2) * (r - 6))) == 0
    J = v + w + 2
    assert sp.expand(J * (J + 1) - W - r) == 0
    T, Rr, L = 2 * (2 * (p + 6) - 3 * r), 2 * r, 8 * H
    assert sp.expand(L - (3 * T + 4) * Rr - T * (T - 20)) == 0
    assert sp.expand(3 * L - 4 * ((3 * T + 4) * p + 2 * T + 24)) == 0
    x = sp.symbols("x")
    Z = x * (x - 20)
    assert sp.expand(4 * Z * (Z + 4 * (3 * x + 4)) * (Z + 12 * (3 * x + 4)) - 4 * x * (x - 20) * (x - 4) ** 2 * (x + 4) * (x + 12)) == 0
    print("Degree three: the identities (2.2), (2.3) and (2.5) hold")
    nd = nt = 0
    first, zeros = [], []
    for T in range(-3, 46):
        if T in (0, 4, 20):
            continue
        a, b, c, d = row(T)
        nd, nt = nd + a, nt + b
        first += c
        zeros += d
    print(f"   rows -3 <= T <= 45 without 0, 4, 20: {nd} divisors, {nt} integral triples")
    for c in first:
        print("   T, R, L, p, 2v, 1+2R+V =", *c)
    for T, p, q in zeros:
        assert q[1] ** 5 * 27 ** 5 < 16 ** 5 * p ** 4
        print(f"   zero in the row t = {Fr(T, 2)}: {text(q)}, v/p = {q[1] / p}")
    assert max(q[1] / p for _, p, q in zeros) == Fr(7, 549)


def orbit(seed, steps):
    x, y = seed
    out = []
    for _ in range(steps):
        out.append((x, y))
        x, y = (11 * x + 39 * y) // 2, (3 * x + 11 * y) // 2
    return out


def infinite_rows():
    sols = sorted({(isqrt(13 * y * y + 36), y) for y in range(0, 60000) if isqrt(13 * y * y + 36) ** 2 == 13 * y * y + 36})
    lists = sorted(s for seed in ((6, 0), (7, 1), (19, 5)) for s in orbit(seed, 12) if s[1] < 60000)
    assert sols == lists
    two = []
    for x, y in lists:
        if x % 13 == 7 and x > 33:
            n = (x - 7) // 13
            q = (2 * n + (y - 3 * n - 3) // 2, (y - 3 * n - 3) // 2, n + 1, n - 2 - (y - 3 * n - 3) // 2)
            assert q[0] + q[3] == 3 * n - 2 and min(q) > 0 and moment(3, *q) == 0
            two.append(q)
    print("   row t = 2:", " ".join(text(q) for q in two[:5]))
    sols = sorted({(isqrt(10 * n * n + 9), n) for n in range(0, 60000) if isqrt(10 * n * n + 9) ** 2 == 10 * n * n + 9})
    lists = []
    for y, n in ((3, 0), (7, 2), (13, 4)):
        while n < 60000:
            lists.append((y, n))
            y, n = 19 * y + 60 * n, 6 * y + 19 * n
    assert sols == sorted(lists)
    ten = []
    for y, n in sorted(lists):
        if n > 4:
            v, p = Fr(y - 3 * n - 1, 2), 3 * n - 4
            w = Fr(n, 2) - v - 2
            assert w.denominator == 1 and 1 <= w < p and v > 0
            q = (p - int(w), v, v + w + 3, int(w))
            assert moment(3, *q) == 0
            ten.append(q)
    print("   row t = 10:", " ".join(text(q) for q in ten[:6]))
    # brute force for small p
    found = set()
    for p in range(2, 200):
        for v2 in range(1, 2 * p):
            v = Fr(v2, 2)
            for w in _zero(p, v):
                found.add((p - w, v, v + w + 3, w))
    found = {q for q in found if q[1] != q[3]}
    known = {q for q in two + ten if q[0] + q[3] < 200} | {(49, Fr(1, 2), Fr(17, 2), 5), (152, 2, 22, 17)}
    assert found == known
    print(f"   all zeros of degree three with p < 200 and v < p: the exchange zeros and {len(found)} others, as in Theorem 1.1")


def _zero(p, v):
    """the numbers v' with D_3 = 0; D_3 decreases in v' """
    lo, hi = 0, p
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if moment(3, p - mid, v, v + mid + 3, mid) > 0:
            lo = mid
        else:
            hi = mid
    return [w for w in (hi,) if w < p and moment(3, p - w, v, v + w + 3, w) == 0]


# ------------------------------------------------------------------------------------------------ tilted beta variables
def table(al, be, m, top, one=1):
    """H_0, ..., H_top from the recurrence (3.1)"""
    s = al + be
    h = [0 * one, one]
    for k in range(top - 1):
        a = (s + k) * (2 * al + m + k + 1) + (al + k) * (2 * s + 2 * m + k) + (m + 1) * (s + m)
        x = (a * h[k + 1] - (al + k) * (2 * al + m + k) * h[k]) / ((2 * s + m + k) * (s + m + 1 + k))
        h.append(sp.cancel(x) if isinstance(x, sp.Expr) else x)
    return h


def signed(m, u, v, u1, v1):
    """for integers: a positive multiple of the signed moment, from the integral formula in [Balance]"""
    f = lambda a, d: [comb(a - 1, i) * factorial(a + d - 2 - i) for i in range(a)]

    def mul(x, y):
        o = [0] * (len(x) + len(y) - 1)
        for i, c in enumerate(x):
            for j, e in enumerate(y):
                o[i + j] += c * e
        return o
    x, y = mul(f(u, v1), f(v, u1)), mul(f(v1, u), f(u1, v))
    k = max(len(x), len(y))
    return sum(((x[i] if i < len(x) else 0) - (y[i] if i < len(y) else 0)) * factorial(m + i) for i in range(k))


def sign(x):
    return (x > 0) - (x < 0)


P4 = lambda z, n: (5 - 7 * z) * n ** 2 - (6 * z ** 2 - 28 * z + 14) * n + 9 * z ** 3 - 9 * z ** 2 - 30 * z + 24
P5 = lambda z, n: ((9 - 11 * z) * n ** 3 - (27 * z ** 2 - 103 * z + 50) * n ** 2 + (3 * z ** 3 + 79 * z ** 2 - 256 * z + 128) * n
                   + 27 * z ** 4 - 111 * z ** 3 + 26 * z ** 2 + 272 * z - 192)


def recurrence():
    n = 0
    for i in range(1, 6):
        for j in range(1, 4):
            for al in range(1, 9):
                for be in range(1, 6):
                    for m in range(1, 9):
                        h = table(al, be, m, i + j, Fr(1))
                        Z = sum((-1) ** l * comb(j, l) * h[i + l] for l in range(j + 1))
                        assert sign(signed(m, al, be + j, al + i, be)) == -sign(Z)
                        assert sign(signed(m, al + i, be, al, be + j)) == sign(Z)
                        n += 1
    print(f"Tilted beta variables: the sign of (3.2) agrees with exact signed moments in {n} cases, both forms")
    al, be, m = sp.symbols("alpha beta m")
    s = al + be
    h = table(al, be, m, 6, sp.Integer(1))
    zero = lambda e: sp.cancel(sp.together(e)) == 0
    assert zero(h[2] - h[3] + (2 * al + m + 1) * (al ** 2 - al * be + al - 2 * be ** 2 - be - be * m)
                / ((s + m + 1) * (s + m + 2) * (2 * s + m + 1)))
    e2 = al ** 2 - al * be + al - 2 * be ** 2 - be - be * m
    assert sp.expand(e2.subs(al, m + 2 * be - 1) - (m - 1) * (m + 2 * be)) == 0
    assert sp.expand(e2.subs(al, m + 2 * be + 1) - (m + 2) * (m + 2 * be + 1)) == 0
    assert zero(h[3] - h[4] + (2 * al + m + 1) * ((al + 2) * (al - 3 * be) * (s + 1) - be * (m - 1) * (m + 2 * s + 4))
                / ((s + m + 1) * (s + m + 2) * (s + m + 3) * (2 * s + m + 1)))
    Ep = 3 * be ** 2 + be * m + 2 * be - m ** 2 + 3 * m - 2
    Em = 3 * be ** 2 + be * m - be - m ** 2 - 5 * m - 6
    a1, a2, a3 = 2 * be + m, 3 * be + 2 * m, 4 * be + 3 * m
    rf = lambda x, k: sp.prod([x + i for i in range(k)])
    forms = {(3, 1): a1 * (a3 - 3) * Ep / (3 * a2 * (a1 - 1) * (a2 - 1) * (a2 + 1)),
             (3, -1): (a3 + 3) * Em / (3 * rf(a2 + 2, 3)),
             (4, 1): a1 * (a3 - 5) * (a3 - 3) / (12 * (a1 - 1) * rf(a2 - 2, 4) * (3 * a1 - 5)) * P4(a1, m),
             (4, -1): -(a3 + 3) * (a3 + 5) / (12 * rf(a2 + 2, 4) * (3 * a1 + 5)) * P4(-a1 - 1, -m - 1),
             (5, 1): a1 * (a3 - 7) * (a3 - 5) / (8 * rf(a2 - 3, 5) * (3 * a1 - 7) * (3 * a1 - 5)) * P5(a1, m),
             (5, -1): (a3 + 3) * (a3 + 5) / (24 * rf(a2 + 2, 5) * (3 * a1 + 5)) * P5(-a1 - 1, -m - 1)}
    for (i, e), f in forms.items():
        assert zero((h[i] - h[i + 1]).subs(al, m + 2 * be + 1 - (i if e == 1 else 0)) - f)
    v = m - 2 * be - 3
    assert sp.expand(Ep - (be + 1) * (be - 2) + v * (v + 3 * be + 3)) == 0
    print("   all factorisations for the offsets (2,1), (3,1), (4,1), (5,1) hold, and E_+ is a difference of two values of W")


def two_degrees():
    zeros = set()
    steps = {}
    for seed in ((6, 0), (7, 1), (19, 5)):
        for k, (x, y) in enumerate(orbit(seed, 24)):
            e = 1 if x % 13 == 7 else -1
            be, m2 = (x - 7 * e) // 13, (x - 7 * e) // 13 - 1 + 4 * e + y
            assert m2 % 2 == 0
            m = m2 // 2
            steps.setdefault((seed, k % 6), set()).add((e, m % 2))
            if be >= 1 and m >= 1:
                zeros.add((e, be, m, x, y))
    assert all(len(s) == 1 for s in steps.values())
    for seed in ((6, 0), (7, 1), (19, 5)):
        odd = {e: [k for k in range(6) if steps[seed, k] == {(e, 1)}] for e in (1, -1)}
        print(f"   orbit of {seed}: odd m at the steps {odd[1]} modulo 6 for epsilon = 1 and {odd[-1]} for epsilon = -1")
    small = {(e, be, m) for e, be, m, _, _ in zeros if be < 400 and m < 1200}
    brute = {(1, b, m) for b in range(1, 400) for m in range(1, 1200) if 3 * b * b + b * m + 2 * b - m * m + 3 * m - 2 == 0}
    brute |= {(-1, b, m) for b in range(1, 400) for m in range(1, 1200) if 3 * b * b + b * m - b - m * m - 5 * m - 6 == 0}
    assert small == brute
    for e, be, m, x, y in sorted(zeros, key=lambda z: z[3])[:10]:
        al = m + 2 * be - 2 if e == 1 else m + 2 * be + 1
        q = (al, be + 1, al + 3, be) if e == 1 else (al + 3, be, al, be + 1)
        how = ""
        if m % 2 and m < 1300:
            assert moment(m, *q) == 0
            how = "moment zero"
        elif m < 400:
            assert signed(m, *q) == 0
            how = "signed moment zero"
        comp = ""
        if e == 1 and be > 2:
            c = (m - 3, m - 2 * be - 3, be + 1, 3 * be + 1 - m)
            assert moment(3, *c) == 0
            comp = "degree three " + text(c)
        print(f"   (x,y)=({x},{y}) epsilon={e:+d} m={m} {text(q)} {how} {comp}".rstrip())


def limits():
    for i, j in ((3, 1), (4, 1), (5, 1), (5, 2), (6, 2), (7, 3)):
        lo, hi = 1 + 1e-9, 2 - 1e-12
        g = lambda w: (i + j) * math.log(w) + j * math.log(2 - w) - j * math.log(2 * w - 1)
        lo = 1.0001
        for _ in range(200):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if g(mid) > 0 else (lo, mid)
        c = (2 + lo + 1 / lo) / 3
        lam = (3 - 2 * c) / (3 * c - 4)
        row = []
        for form in (1, -1):
            m = 10 ** 6
            Z = lambda be: sum((-1) ** l * comb(j, l) * H for l, H in enumerate(table(m + 2 * be + j - (i if form == 1 else 0), be, m, i + j, Fr(1))[i:]))
            a, b = Fr(1, 2), Fr(20 * m)
            sa, signs = sign(Z(b)), 0
            pts = [Fr(m * k, 40) for k in range(1, 400)]
            ss = [sign(Z(x)) for x in pts]
            signs = sum(x != y for x, y in zip(ss, ss[1:]))
            k = next(k for k in range(len(ss) - 1) if ss[k] != ss[k + 1])
            a, b = pts[k], pts[k + 1]
            for _ in range(40):
                mid = Fr(round((a + b) * 2 ** 20), 2 ** 21)
                a, b = (mid, b) if sign(Z(mid)) == ss[k] else (a, mid)
            assert signs == 1
            row.append(float(a) / m)
        print(f"   offset ({i},{j}): lambda = {lam:.6f}, beta/m at m = 10^6: {row[0]:.6f} {row[1]:.6f}")


def four_and_five():
    z = sp.symbols("z")
    n = sp.symbols("n")
    assert sp.expand(343 * P4(sp.Rational(5, 7), n) - 144 * (7 * n + 3)) == 0
    sol = set()
    for k in range(1, 145):
        q = sp.Poly(sp.cancel(1016064 * P4(z, (k * (7 * z - 5) - 432) / sp.Integer(1008)) / (7 * z - 5)), z)
        a, b, c = [int(x) for x in q.all_coeffs()]
        assert (a, b, c) == (1306368 - 6048 * k - 49 * k * k, 70 * k * k + 34272 * k, -(25 * k * k + 18432 * k + 6283008)) and a
        D = b * b - 4 * a * c
        if D >= 0 and isqrt(D) ** 2 == D:
            for s in (1, -1):
                x = Fr(-b + s * isqrt(D), 2 * a)
                y = Fr(k * (7 * x - 5) - 432, 1008)
                if x.denominator == y.denominator == 1:
                    sol.add((k, int(x), int(y)))
    print("Offset (4,1): k, z, n =", *sorted(sol))
    assert sol == {(48, 2, 0), (48, -4, -2)} and moment(1, 8, 1, 4, 2) == 0
    # the certificate for the offset (5,1)
    w, N = sp.symbols("w N")
    lam = {3: -1137617718939174, 4: 349236809553247, 5: -60455937823259, 6: 5707402642480}
    q = {m[0]: c for m, c in sp.Poly(sp.expand(P5((9 - w) / sp.Integer(11), N)), N).terms()}
    assert sp.expand(q[3] - w) == 0
    D = {k: sp.Integer(c) for k, c in lam.items()}
    for i in (6, 5, 4, 3):
        lead = D.get(i, 0)
        for k, c in q.items():
            D[i - 3 + k] = sp.expand(D.get(i - 3 + k, 0) - lead * c / w)
        assert D[i] == 0
    s = N / w
    small = sp.Rational(627200, 1331) / w * (
        6617995266786 + 2861655483005 * s - 299029591661955 * s ** 2
        + (33715542615085 + 749004842629120 * s + 833860346704000 * s ** 2) / w
        + (-700592663740165 - 1386157459456000 * s) / w ** 2 - sp.Integer(38394986448000) / w ** 3)
    rest = sp.expand(sum(c * N ** k for k, c in D.items()) - small)
    rest = sp.Poly(sp.expand(rest.subs(w, 9 - 11 * z)), z, N)
    assert all(c.is_integer for c in rest.coeffs())
    print(f"Offset (5,1): the rest of the remainder is a polynomial with {len(rest.terms())} terms and integral coefficients, the largest is {max(abs(c) for c in rest.coeffs())}")
    f = lambda r: -11 * r ** 3 - 27 * r ** 2 + 3 * r + 27
    h = lambda r: 9 * r ** 3 + 103 * r ** 2 + 79 * r - 111
    df = lambda r: 33 * r ** 2 + 54 * r - 3
    lo, hi = Fr(3, 4), Fr(1)
    for _ in range(140):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    zl, zh = h(lo) / df(hi), h(hi) / df(lo)        # h and -f' are positive and increasing here

    def convergent(x, H):
        a = math.floor(x)
        p0, q0, p1, q1 = 1, 0, a, 1
        x -= a
        while x:
            x = 1 / x
            a = math.floor(x)
            if a * q1 + q0 > H:
                break
            p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
            x -= a
        return p1, q1
    count = 0
    for e in range(5, 52):
        H = 2 ** e
        A, B = convergent((lo + hi) / 2, H)
        assert math.gcd(A, B) == 1 and 1 <= B <= H and max(abs(B * lo - A), abs(B * hi - A)) <= Fr(1, H)
        k0 = math.floor(B * zl)
        assert k0 == math.floor(B * zh)
        for k in range(k0 - 32, k0 + 34):
            res = -k * pow(A, -1, B) % B if B > 1 else 0
            for a, b in ((H, 2 * H - 1), (1 - 2 * H, -H)):
                x = a + (res - a) % B
                while x <= b:
                    y, r = divmod(A * x + k, B)
                    assert r == 0
                    count += 1
                    assert not (0 < y * x < x * x and P5(x, y) == 0)
                    x += B
    assert not [1 for x in range(-31, 32) for y in range(-31, 32) if 0 < y * x < x * x and P5(x, y) == 0]
    print(f"   {count} pairs (z,n) with 32 <= |z| < 2^52 were tested, and all with |z| <= 31: no zero")


# ------------------------------------------------------------------------------------------------ large spins
SIX = [[1169170200, 3117787200, 2078524800], [162384750, 8660520, 5773680], [-23127525, -133472610, -88981740],
       [-9743085, 12394701, 8263134], [-1679130, 1516833, 1011222], [-80460, 32106, 21404]]
LAST = [-14766405300, 52862565060, 609654606075, 1636728542901, 1996983983502, 1161126242028, 258028053784]


def large():
    from flint import fmpq, fmpq_mpoly_ctx
    R = fmpq_mpoly_ctx.get(["h", "f", "c"])        # f is phi, c is chi
    h, f, c = R.gens()
    one, nul = R.constant(1), R.constant(0)

    def mul(a, b, N):
        o = [nul] * (N + 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                if i + j <= N:
                    o[i + j] = o[i + j] + x * y
        return o

    def run(H, N, steps):
        """O_0, ..., O_steps modulo nu^(N+1); H is the symbol h or a number"""
        g = 2 * H + one
        t = (c * 4 - one * 9) * H * (2 * H + one * 3) * fmpq(2, 135)
        d = lambda n: [(4 * H - one * (6 * n)) * fmpq(1, 3), (2 * H * g - one * (6 * n * n) + t) * fmpq(1, 3)]
        e = lambda n: mul([one, one * (n - 1)], [one, f * (g - one * n), f * (g - one * n) * (g + one * (n - 1))], N)
        E, O, out = [one] + [nul] * N, [nul] * (N + 1), []
        for j in range(steps + 1):
            a, b = mul(d(2 * j), E, N), mul(e(2 * j), O, N)
            O = [(x + y * (2 * j)) * fmpq(1, 2 * j + 1) for x, y in zip(a, b)]
            out.append(O)
            a, b = mul(e(2 * j + 1), E, N), mul([nul, f], mul(d(2 * j + 1), O, N), N)
            E = [x + y for x, y in zip(a, b)]
        return out

    def solve(G, start, n, al):
        """l_0 = start, l_1, ..., l_n with G = 0, and G_0 = al (start - phi)"""
        L = [start]
        for i in range(1, n + 1):
            s = nul
            Ls = L + [nul] * (i + 1 - len(L))
            pw = [[one] + [nul] * i]
            for k in range(1, i + 1):
                for (a, b, q), x in G[k].to_dict().items():
                    while len(pw) <= b:
                        pw.append(mul(pw[-1], Ls, i))
                    s = s + pw[b][i - k] * h ** a * c ** q * x
            s, r = divmod(s, al)
            assert r == 0
            L.append(s)
        return L

    # all h at once: interpolation in j
    data = run(h, 6, 19)
    G = []
    for k in range(0, 7):
        col = [O[k] for O in data]
        total, binom = nul, one
        for i in range(20):
            if i > 3 * k + 1:
                assert col[0] == 0                  # the degree in j is at most 3k+1
            total = total + col[0] * binom
            binom = binom * (h - one * i) * fmpq(1, i + 1)
            col = [y - x for x, y in zip(col, col[1:])]
        G.append(total)
    assert G[0] == 0
    G = G[1:]
    al = h * (2 * h + one * 3) * fmpq(8, 405)
    assert G[0] == al * (c - f)
    assert all(b + q <= k + 1 for k, x in enumerate(G) for (a, b, q) in x.to_dict())
    # the quotients by al are rational in h, so l_i is computed for numbers h and compared
    print("Large spins: G_0 = alpha (chi - phi) for all h, and the degrees of G_0, ..., G_5 are as stated")
    val = lambda p, H: p.subs({"h": H})
    for H in range(1, 31):
        Gh = [val(x, H) for x in G]
        direct = run(one * H, 6, H)[H]
        assert direct[0] == 0 and direct[1:] == Gh
        a0 = one * fmpq(8 * H * (2 * H + 3), 405)
        l0 = solve(Gh, c, 3, a0)
        assert all(x.degrees()[2] <= i + 1 for i, x in enumerate(l0))
        S = l0[1] ** 3 - c * l0[1] * l0[2] * 2 + c ** 2 * l0[3]
        T = nul
        for k, r in enumerate(SIX):
            T = T + c ** k * (r[0] + r[1] * H + r[2] * H * H)
        assert S == (c * 4 - one * 9) * T * fmpq(-8 * (4 * H + 3), 1856598975)
        if H >= 2:
            assert S.degrees()[2] == 6
            z = solve([x.subs({"c": 0}) for x in Gh], nul, 5, a0)
            l = [fmpq(0)] + [next(iter(x.to_dict().values())) for x in z[1:]]
            assert l[1] == fmpq(12 * (4 * H + 3), 7)
            lhs = l[2] ** 4 - 3 * l[1] * l[2] ** 2 * l[3] + l[1] ** 2 * l[3] ** 2 + 2 * l[1] ** 2 * l[2] * l[4] - l[1] ** 3 * l[5]
            assert lhs == fmpq(-36864 * (H - 1) * (2 * H + 5), 5667519983125) * sum(x * H ** k for k, x in enumerate(LAST))
    print("   h = 1, ..., 30: the interpolation agrees with the direct recurrence, and l_1, ..., l_5 give (5.7) and the numbers of part 3")
    bound_in_h(G, al, h, f, c, one, nul, mul, fmpq)
    y, z, x, H = sp.symbols("y z x H")
    T = sum(x ** k * (r[0] + r[1] * H + r[2] * H ** 2) for k, r in enumerate(SIX))
    far = sp.Poly(sp.expand(T.subs({H: y + 2, x: z + 5})), y, z)
    near = sp.Poly(sp.expand(sum(c0.subs(H, y + 2) * (5 * z) ** k * (1 + z) ** (5 - k) for k, c0 in enumerate([r[0] + r[1] * H + r[2] * H ** 2 for r in SIX]))), y, z)
    assert len(far.coeffs()) == len(near.coeffs()) == 18 and min(far.coeffs()) > 0 and min(near.coeffs()) > 0
    print(f"   the sum in (5.7) is positive for h >= 2 and chi >= 0: least coefficients {min(near.coeffs())} and {min(far.coeffs())}")
    t = sp.symbols("t")
    S1 = -sp.Rational(56, 1856598975) * (4 * x - 9) * T.subs(H, 1)
    assert sp.expand(S1.subs(x, sp.Rational(9, 4) * (1 + sp.Rational(3, 2) * t)) - 3 * sp.Rational(9, 8) ** 4 * t * (t - 10) * (t - 2) ** 2 * (t + 2) * (t + 6)) == 0
    print("   h = 1: the polynomial is 3 (9/8)^4 t (t-10) (t-2)^2 (t+2) (t+6)")


def bound_in_h(G, al, h, f, c, one, nul, mul, fmpq):
    """l_i for the symbol h: l_i = m_i / al^(e_i) with polynomials m_i, then the identities are checked as polynomials"""
    def solve(G, start, n):
        # write l_i = a_i / al^(2i-1); pad all terms to this denominator
        a = [start]
        ex = [0] + [2 * i - 1 for i in range(1, n + 1)]
        for i in range(1, n + 1):
            s = nul
            for k in range(1, i + 1):
                for (x, b, q), y in G[k].to_dict().items():
                    # coefficient of nu^(i-k) in (sum l_r nu^r)^b
                    term = {(0, 0): one}
                    for _ in range(b):
                        new = {}
                        for (d, e), v in term.items():
                            for r in range(0, i - k - d + 1):
                                key = (d + r, e + ex[r])
                                new[key] = new.get(key, nul) + v * a[r]
                        term = new
                    for (d, e), v in term.items():
                        if d == i - k:
                            s = s + v * h ** x * c ** q * y * al ** (2 * i - 2 - e)
            a.append(s)
        return a, ex
    a, ex = solve(G, c, 3)
    lhs = a[1] ** 3 * al ** 2 - c * a[1] * a[2] * al * 2 + c ** 2 * a[3]                       # times al^(-5)
    T = nul
    for k, r in enumerate(SIX):
        T = T + c ** k * (one * r[0] + h * r[1] + h ** 2 * r[2])
    assert lhs == (c * 4 - one * 9) * T * (h * 4 + one * 3) * fmpq(-8, 1856598975) * al ** 5
    a, ex = solve([x.subs({"c": 0}) for x in G], nul, 5)
    assert a[1] == al * (h * 4 + one * 3) * fmpq(12, 7)
    lhs = (a[2] ** 4 * al ** 0 - a[1] * a[2] ** 2 * a[3] * al ** 0 * 3 + a[1] ** 2 * a[3] ** 2 * al ** 0
           + a[1] ** 2 * a[2] * a[4] * al ** 0 * 2 - a[1] ** 3 * a[5] * al ** 0)               # every term has al^(-12)
    L = nul
    for k, x in enumerate(LAST):
        L = L + h ** k * x
    assert lhs == (h - one) * (h * 2 + one * 5) * L * fmpq(-36864, 5667519983125) * al ** 12
    print("   the same two identities hold as polynomials in h")


# ------------------------------------------------------------------------------------------------ the two long runs
def _rows(r):
    """the same test for many rows. The divisors are kept modulo 3T+4, and only those with L = T(T-20) are written out"""
    import numpy as np
    lo, hi = r
    factors = {n: [] for n in range(lo - 20, hi + 12)}
    rest = {n: n for n in factors}
    for q in _primes:
        for n in range(-(-(lo - 20) // q) * q, hi + 12, q):
            e = 0
            while rest[n] % q == 0:
                rest[n], e = rest[n] // q, e + 1
            factors[n].append((q, e))
    for n, x in rest.items():
        if x > 1:
            factors[n].append((x, 1))
    tested, out = 0, []
    for T in range(lo, hi):
        f = {2: 2}
        for n in (T, T - 20, T - 4, T - 4, T + 4, T + 12):
            for q, e in factors[n]:
                f[q] = f.get(q, 0) + e
        assert math.prod(q ** e for q, e in f.items()) == 4 * T * (T - 20) * (T - 4) ** 2 * (T + 4) * (T + 12)
        M, a, residues = 3 * T + 4, T * (T - 20), np.ones(1, dtype=np.int64)
        for q, e in f.items():
            residues = (residues[:, None] * np.array([pow(q, k, M) for k in range(e + 1)], dtype=np.int64)[None, :] % M).ravel()
        tested += len(residues)
        for i in np.nonzero(residues == a % M)[0]:
            i, L = int(i), 1
            for q, e in reversed(f.items()):
                i, k = divmod(i, e + 1)
                L *= q ** k
            R = (L - a) // M
            if R <= 12 or (3 * R + T) % 4:
                continue
            p = (3 * R + T - 24) // 4
            V, m = divmod(4 * R * (R - 4) * (R - 12), L)
            if p < 2 or m:
                continue
            y, z = isqrt((p + 5) ** 2 + V), isqrt(1 + 2 * R + V)
            if y * y != (p + 5) ** 2 + V or z * z != 1 + 2 * R + V:
                continue
            k, c = y - p - 5, z - y + p
            if k > 0 and c % 2 == 0 and 1 <= c // 2 <= p - 1:
                out.append((T, p, text((p - c // 2, Fr(k, 2), Fr(k + c, 2) + 3, c // 2))))
    return tested, out


_primes = [n for n in range(2, 1500) if all(n % k for k in range(2, isqrt(n) + 1))]


def far(top=2000000):
    from multiprocessing import Pool
    assert top + 12 < _primes[-1] ** 2
    for T in (21, 36, 40, 42, 45, 1000, 1001):
        n, z = _rows((T, T + 1))
        assert n == len(divisors([4, T, T - 20, T - 4, T - 4, T + 4, T + 12])) and [(x, p) for x, p, _ in z] == [(x, p) for x, p, _ in row(T)[3]]
    with Pool() as P:
        parts = P.map(_rows, [(s, min(s + 500, top + 1)) for s in range(21, top + 1, 500)], chunksize=1)
    print(f"All rows 21 <= T <= {top}, that is t <= {top // 2}: {sum(n for n, _ in parts)} divisors")
    print("   zeros (T, p, shapes):", *sorted(z for _, out in parts for z in out))


def search(PM=1300, GM=61, small=260):
    import numpy as np
    q = 2147483629

    def positive(g, p, v, w):
        W, r = v * (v + p + 2 * g - 1), (w + g - 1) * (w + g) + v * (2 * w - p)
        a, b = np.zeros_like(w), np.ones_like(w)
        for n in range(g):
            x = ((g - 1 - 2 * n) * p + g * (g - 1) - 2 * n * n - r) * b + n * (p + n - 1) * (W + (g - n) * (p + g + n - 1)) * a
            s = np.maximum(np.abs(b), np.abs(x)) + 1e-300
            a, b = b / s, x / s
        return b > 0

    def residue(g, p, v2, w):
        v = v2 * pow(2, -1, q) % q
        W, r = v * ((v + p + 2 * g - 1) % q) % q, ((w + g - 1) * (w + g) + v * ((2 * w - p) % q) % q) % q
        a, b = np.zeros_like(w), np.ones_like(w)
        for n in range(g):
            x = (((g - 1 - 2 * n) * p + g * (g - 1) - 2 * n * n - r) % q * b
                 + (n * (p + n - 1) % q) * ((W + (g - n) * (p + g + n - 1)) % q) % q * a) % q
            a, b = b, x
        return b
    P, V2, X = (x.ravel() for x in np.meshgrid(np.arange(2, small + 1), np.arange(1, small + 1), np.arange(1, small), indexing="ij"))
    keep = (V2 <= P) & (X < P)
    everything = P[keep], V2[keep], X[keep]                 # for p <= small every v' is tested
    P, V2 = np.meshgrid(np.arange(small + 1, PM + 1), np.arange(1, PM + 1), indexing="ij")
    keep = V2 <= P
    P, V2 = P[keep], V2[keep]                               # above it v' is located by the sign, because D_g falls with v'
    Pf, Vf = P.astype(np.longdouble), V2.astype(np.longdouble) / 2
    out, incomplete = [], []
    for g in range(3, GM + 1, 2):
        lo, hi = np.zeros(len(P), dtype=np.int64), P.copy()
        for _ in range(int(np.ceil(np.log2(PM))) + 1):
            mid = (lo + hi) // 2
            act = hi - lo > 1
            pos = positive(g, Pf, Vf, np.maximum(mid, 1).astype(np.longdouble))
            lo, hi = np.where(act & pos, mid, lo), np.where(act & ~pos, mid, hi)
        exchange = set()
        for p_, v_, w in [everything] + [(P, V2, x) for x in (lo - 1, lo, hi, hi + 1)]:
            i = np.nonzero((w >= 1) & (w <= p_ - 1))[0]
            i = i[residue(g, p_[i], v_[i], w[i]) == 0]
            for k in i:
                p, v, x = int(p_[k]), Fr(int(v_[k]), 2), int(w[k])
                if moment(g, p - x, v, v + x + g, x) == 0:
                    if v == x:
                        exchange.add((p, x))
                    elif (g, p, v, x) not in out:
                        out.append((g, p, v, x))
        if len(exchange) != sum(1 for v in range(1, PM) if 3 * v + g <= PM and 2 * v <= 3 * v + g):
            incomplete.append(g)
    print(f"Zeros with p <= {PM}, 2v <= p and odd 3 <= g <= {GM}. For p <= {small} every v' was tested, above it the signs are in floating point.")
    print(f"Degrees at which a known exchange zero was missed: {incomplete or 'none'}. Number of other zeros: {len(out)}")
    for g, p, v, x in sorted(out):
        print(f"   g = {g}, p = {p}, shapes {text((p - x, v, v + x + g, x))}")


if __name__ == "__main__":
    if sys.argv[1:] == ["far"]:
        far()
    elif sys.argv[1:] == ["search"]:
        search()
    else:
        degree_three()
        infinite_rows()
        recurrence()
        two_degrees()
        limits()
        four_and_five()
        large()
