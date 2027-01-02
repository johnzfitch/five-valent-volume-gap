"""Numbers for the paper "Which Spin to Leave Out".

The matrices are built from spin matrices, in the basis of monomials x^(2j-r) y^r, with entries modulo the prime
134217689. Polynomials, determinants and the numbers k use exact fractions or integers. Spins are doubled in the
code, except where a function says something else. A case is written as a, b, c; d; J, where d is left out.
Needs numpy and sympy. Run: python omission.py > omission.txt
"""
import itertools, math, random
from fractions import Fraction as Fr
import numpy as np
import sympy as sp

P = 134217689
HALF = pow(2, -1, P)
random.seed(7)


# ------------------------------------------------------------------------------------------------ linear algebra
def mm(a, b):
    return (a @ b) % P


def inv(x):
    return pow(int(x) % P, -1, P)


def rref(a):
    a = a.copy() % P
    r, piv = 0, []
    for c in range(a.shape[1]):
        if r == a.shape[0]:
            break
        k = np.nonzero(a[r:, c])[0]
        if len(k) == 0:
            continue
        k = r + k[0]
        if k != r:
            a[[r, k]] = a[[k, r]]
        a[r] = a[r] * inv(a[r, c]) % P
        q = a[:, c].copy()
        q[r] = 0
        nz = np.nonzero(q)[0]
        a[nz] = (a[nz] - q[nz, None] * a[r][None, :]) % P
        piv.append(c)
        r += 1
    return a, piv


def rank(a):
    return len(rref(a)[1]) if a.size else 0


def kernel(a):
    r, piv = rref(a)
    free = [c for c in range(a.shape[1]) if c not in set(piv)]
    k = np.zeros((a.shape[1], len(free)), dtype=np.int64)
    for j, c in enumerate(free):
        k[c, j] = 1
        for i, q in enumerate(piv):
            k[q, j] = -r[i, c] % P
    return k


def restrict(x, w):
    """the matrix of x on the invariant space spanned by the independent columns of w"""
    r, piv = rref(w.T)
    b = r[:len(piv)].T
    y = mm(x, b)
    assert (mm(b, y[piv]) == y).all()
    return y[piv]


# ------------------------------------------------------------------------------------------------ three spins
def words(ts, m):
    """the numbers of lowered spinors on the three sites for the weight m/2"""
    low = (sum(ts) - m) // 2
    return [(i, j, low - i - j) for i in range(ts[0] + 1) for j in range(ts[1] + 1) if 0 <= low - i - j <= ts[2]]


def move(ts, src, dst, kind):
    """total raising (+1) or lowering (-1) between two lists of words"""
    at = {w: i for i, w in enumerate(dst)}
    x = np.zeros((len(dst), len(src)), dtype=np.int64)
    for c, w in enumerate(src):
        for i in range(3):
            q = list(w)
            q[i] -= kind
            k = at.get(tuple(q))
            if k is not None:
                x[k, c] += w[i] if kind == 1 else ts[i] - w[i]
    return x


def block(ts, h, m):
    """the coefficients of s and 1 in t_h(s) on the weight m/2; h is a residue"""
    ws = words(ts, m)
    at = {w: i for i, w in enumerate(ws)}
    n = len(ws)
    X, Y = np.zeros((n, n), dtype=np.int64), np.zeros((n, n), dtype=np.int64)

    def paths(w, row, col):
        """the entry (row, col) of the product of the three factors s + sigma.J, applied to a word; the third factor acts first"""
        state = {(col, w): [1]}
        for site in (2, 1, 0):
            new = {}
            for (q, v), p in state.items():
                r, t = v[site], ts[site]
                z = (t - 2 * r) * HALF % P
                up = v[:site] + (r - 1,) + v[site + 1:]
                dn = v[:site] + (r + 1,) + v[site + 1:]
                out = [(q, v, z if q == 0 else -z, 1)]
                if q == 0 and r:                 # row 1 column 0 is J+
                    out.append((1, up, r, 0))
                if q == 1 and r < t:             # row 0 column 1 is J-
                    out.append((0, dn, t - r, 0))
                for q2, v2, c0, c1 in out:
                    a = new.setdefault((q2, v2), [0] * (len(p) + 1))
                    for k, x in enumerate(p):
                        a[k] = (a[k] + c0 * x) % P
                        a[k + 1] = (a[k + 1] + c1 * x) % P
            state = new
        return {v: p for (q, v), p in state.items() if q == row}
    for c, w in enumerate(ws):
        for v, p in paths(w, 0, 0).items():
            X[at[v], c] += p[0] - h * p[1]
            Y[at[v], c] += -h * p[0]
        for v, p in paths(w, 1, 1).items():
            X[at[v], c] += p[0] + h * p[1]
            Y[at[v], c] += h * p[0]
        for i in range(3):
            if w[i] < ts[i]:
                q = w[:i] + (w[i] + 1,) + w[i + 1:]
                for v, p in paths(q, 1, 0).items():
                    X[at[v], c] -= (ts[i] - w[i]) * p[1]
                    Y[at[v], c] -= (ts[i] - w[i]) * p[0]
        X[:, c] %= P
        Y[:, c] %= P
    return X, Y


def states(ts, d, j):
    """a basis of the true states W in V[d - J], as columns"""
    m = d - j
    x = np.eye(len(words(ts, m)), dtype=np.int64)
    for k in range(j + 1):
        src, dst = words(ts, m + 2 * k), words(ts, m + 2 * k + 2)
        x = mm(move(ts, src, dst, 1), x)
    return kernel(x)


def aligned(ts, m):
    return np.array([[math.prod(math.comb(t, r) for t, r in zip(ts, w)) % P] for w in words(ts, m)], dtype=np.int64)


def number(ts, d, j):
    """the number of states of the five spins"""
    return sum(1 for e in range(abs(ts[0] - ts[1]), ts[0] + ts[1] + 1, 2) for f in range(abs(ts[2] - d), ts[2] + d + 1, 2)
               if abs(e - f) <= j <= e + f and (e + f + j) % 2 == 0)


# ------------------------------------------------------------------------------------------------ the conditions
def expand(roots, top):
    c = [1]
    for r in roots:
        c = [((c[i - 1] if i else 0) - r * (c[i] if i < len(c) else 0)) % P for i in range(len(c) + 1)]
    return c + [0] * (top - len(c))


class Conditions:
    """reduction to linear polynomials over commuting matrices X, Y; the four parameters and J are residues"""

    def __init__(self, l, j, N, X, Y):
        self.N, self.X, self.Y, self.j = N, X, Y, j
        self.one = np.eye(len(X), dtype=np.int64)
        self.kappa = (j * (j + 1) - sum(x * (x + 1) for x in l)) % P
        self.up, self.lo = expand([-x % P for x in l], 5), expand(l, 5)
        self.rows = [self.image(r) for r in range(N + 1)]

    def image(self, r):
        c = [0] * (r + 5)
        for i in range(5):
            for k in range(r + 1):
                b = math.comb(r, k)
                c[i + k] += self.up[i] * b * (-1) ** (r - k) + self.lo[i] * b
        c[r + 4] -= 2
        c[r + 2] -= self.kappa
        c = [x % P for x in c]
        assert c[r + 4] == c[r + 3] == 0 and c[r + 2] == (self.N - r) * (self.N + 2 * self.j + 1 - r) % P
        return c[:r + 3]

    def reduce(self, p):
        p = [x % P for x in p] + [0 * self.one] * (self.N + 2 - len(p))
        for k in range(self.N + 1, 1, -1):
            r = k - 2
            q = p[k] * inv(self.rows[r][k]) % P
            for i, x in enumerate(self.rows[r]):
                p[i] = (p[i] - x * q) % P
            p[r + 1] = (p[r + 1] + mm(q, self.X)) % P
            p[r] = (p[r] + mm(q, self.Y)) % P
        return p[1] if len(p) > 1 else 0 * self.one, p[0]

    def ends(self):
        p = [x * self.one % P for x in self.rows[self.N][:self.N + 2]]
        p += [0 * self.one] * (self.N + 2 - len(p))
        p[self.N + 1] = (p[self.N + 1] - self.X) % P
        p[self.N] = (p[self.N] - self.Y) % P
        return list(self.reduce(p))

    def string(self, t, i):
        """the coefficient of u^i in Delta for the spin t/2"""
        L = t + 1
        z = [expand([(-t + 2 * k) * HALF % P for k in range(L)], L + 1)]
        for q in range(1, i + 1):
            prev = z[-1]
            z.append([-(a + 1) * (prev[a + 1] if a + 1 <= L else 0) * inv(q) % P for a in range(L + 1)])
        lin = [[self.reduce([x * self.one % P for x in ([0] + c if k else c)]) for c in z] for k in (1, 0)]
        return sum((mm(lin[0][a][0], lin[1][i - a][1]) - mm(lin[0][a][1], lin[1][i - a][0])) % P for a in range(i + 1)) % P

    def listed(self, spins):
        """the length conditions of the listed (doubled) spins at their places in the two lists"""
        res = []
        for par in (0, 1):
            for i, t in enumerate(sorted(t for t in spins if t % 2 == par)):
                if t + 1 <= self.N:
                    res.append(self.string(t, i))
        return res


def name(x):
    return str(x // 2) if x % 2 == 0 else f"{x}/2"


def label(ts, d, j):
    return ", ".join(map(name, ts)) + "; " + name(d) + "; " + name(j)


def half(x):
    return x * HALF % P


def conditions(ts, h, j, N, X, Y):
    """conditions for three spins ts, a fourth parameter h/2 and the common spin j/2, on commuting matrices"""
    return Conditions([half(t) for t in ts] + [half(h)], half(j), N, X, Y)


def common_kernel(ts, d, j, X, Y):
    c = conditions(ts, d, j, (sum(ts) + d - j) // 2, X, Y)
    return len(X) - rank(np.vstack(c.ends() + c.listed(tuple(ts) + (d,))))


def local(X, Y):
    """dimension of the generalised eigenspace at X = Y = 0, and a basis of it"""
    g = (X + 54321 * Y) % P
    for _ in range(5):
        g = mm(g, g)
    return kernel(g)



Q = 32003
X0, Y0, s0, u0 = sp.symbols("X Y s u")


def ring(params, J, marks):
    """conditions as polynomials in X, Y for four (true) parameters and the listed spins; also the function giving Delta"""
    N = int(sum(params) - J)
    if N < 0:
        return None, None
    up, lo = sp.prod([s0 + x for x in params]), sp.prod([s0 - x for x in params])
    tau = 2 * s0 ** 4 + (J * (J + 1) - sum(x * (x + 1) for x in params)) * s0 ** 2 + X0 * s0 + Y0
    op = lambda p: sp.Poly(sp.expand(up * p.subs(s0, s0 - 1) + lo * p.subs(s0, s0 + 1) - tau * p), s0)
    im = [op(s0 ** r) if r else op(sp.Integer(1)) for r in range(N + 1)]

    def reduce(p):
        p = sp.Poly(p, s0)
        for k in range(N + 1, 1, -1):
            c = p.coeff_monomial(s0 ** k)
            p = sp.Poly(sp.expand(p.as_expr() - c / im[k - 2].coeff_monomial(s0 ** k) * im[k - 2].as_expr()), s0)
        return p.coeff_monomial(s0), p.coeff_monomial(1)

    def delta(l, i):
        Z = sp.expand(sp.prod([s0 - u0 - (k - l) for k in range(int(2 * l) + 1)]))
        x, y = reduce(sp.expand(s0 * Z)), reduce(Z)
        return sp.Poly(sp.expand(x[0] * y[1] - x[1] * y[0]), u0).coeff_monomial(u0 ** i)
    eqs = list(reduce(im[N].as_expr()))
    for par in (0, sp.Rational(1, 2)):
        for i, l in enumerate(sorted(x for x in marks if (x - par) % 1 == 0)):
            if 2 * l + 1 <= N:
                eqs.append(delta(l, i))
    return [e for e in eqs if e != 0], delta


def whole(e):
    return sp.Poly(e, X0, Y0, domain="QQ").clear_denoms()[1].as_expr()


def basis(eqs):
    return sp.groebner([whole(e) for e in eqs], X0, Y0, order="grevlex", modulus=Q)


def size(g):
    if g.exprs == [1]:
        return 0
    lead = [sp.Poly(e, X0, Y0).monoms(order="grevlex")[0] for e in g.exprs]
    top = max(max(m) for m in lead) + 1
    return sum(1 for i in range(top + 1) for k in range(top + 1) if not any(i >= m[0] and k >= m[1] for m in lead))


def pi(b, c, top):
    """the monic polynomials pi_0, ..., pi_top of two spins b, c (true fractions)"""
    gam = lambda r: Fr(r) * (2 * b - r + 1) * (2 * c - r + 1) * (2 * b + 2 * c - r + 2) / (4 * (2 * b + 2 * c - 2 * r + 1) * (2 * b + 2 * c - 2 * r + 3))
    res = [[Fr(1)], [Fr(0), Fr(1)]]
    for r in range(1, top):
        q = [Fr(0)] + res[r]
        for i, x in enumerate(res[r - 1]):
            q[i] -= gam(r) * x
        res.append(q)
    return res[:top + 1], [None] + [gam(r) for r in range(1, top + 1)]


def ev(p, x):
    v = Fr(0)
    for c in reversed(p):
        v = v * x + c
    return v


def values(b, c, top, x):
    """pi_r(x) for r = 0, ..., top"""
    out = [Fr(1), Fr(x)]
    for r in range(1, top):
        g = Fr(r) * (2 * b - r + 1) * (2 * c - r + 1) * (2 * b + 2 * c - r + 2) / (4 * (2 * b + 2 * c - 2 * r + 1) * (2 * b + 2 * c - 2 * r + 3))
        out.append(x * out[r] - g * out[r - 1])
    return out[:top + 1]


def shape(ts, d, j, y0):
    """at X = 0, Y = y0: dimension of V[m], of W, of the generalised and of the joint eigenspace, and a check of the algebra"""
    X, Y = block(ts, half(d), d - j)
    y = (Y - int(y0.numerator) * inv(y0.denominator) * np.eye(len(Y), dtype=np.int64)) % P
    g = local(X, y)
    x1, y1 = (restrict(X, g), restrict(y, g)) if g.shape[1] else (None, None)
    return X, Y, y, g, x1, y1


C = lambda x: x * (x + 1)

# ------------------------------------------------------------------------------------------------ Theorem 1.1
print("Theorem 1.1: which spin is left out")
count = small = 0
found = []
seen = set()
while count < 2500:
    top = random.choice((5, 7, 9, 12, 16))
    l = [random.randrange(top) for _ in range(4)]
    d, ts = l[3], tuple(sorted(l[:3]))
    j = random.randrange(sum(l) % 2, sum(l) + 1, 2)
    if (ts, d, j) in seen or abs(d - j) > sum(ts):
        continue
    seen.add((ts, d, j))
    n, w = len(words(ts, d - j)), number(ts, d, j)
    if n > 150 or w in (0, n):
        continue
    X, Y = block(ts, half(d), d - j)
    K = common_kernel(ts, d, j, X, Y)
    if d < ts[0]:
        small += 1
        if K != w:
            found.append(label(ts, d, j))
    else:
        assert K == w
        count += 1
print(f"   {count} random cases in which d is not smaller than the other three spins: the conditions always leave exactly the true states")
print(f"   {small} random cases in which it is: exceptions", found)


# ------------------------------------------------------------------------------------------------ Lemma 2.3
print("Lemma 2.1: one step in a list. Rings by Groebner bases modulo the prime 32003")
R = sp.Rational


def interval(params, J, sites):
    """the determinant of the operator with these four numbers on the sites, without neighbours outside"""
    kap = J * (J + 1) - sum(x * (x + 1) for x in params)
    up, lo = lambda s: sp.prod([s + x for x in params]), lambda s: sp.prod([s - x for x in params])
    a, b = sp.Integer(0), sp.Integer(1)
    for i, s in enumerate(sites):
        t = -(2 * s ** 4 + kap * s ** 2 + X0 * s + Y0)
        a, b = b, sp.expand(t * b - (lo(s - 1) * up(s) * a if i else 0))
    return b


count = 0
for params, marks, l, t in (((1, 2, R(7, 3), R(5, 7)), (), 1, 2), ((0, 1, R(7, 3), R(5, 7)), (), 0, 1), ((0, 2, R(7, 3), R(5, 7)), (), 0, 2),
                            ((R(1, 2), R(3, 2), 1, R(5, 7)), (1,), R(1, 2), R(3, 2)), ((1, 1, 2, R(5, 7)), (1,), 1, 2), ((0, 1, 2, 2), (0,), 1, 2),
                            ((R(1, 2), R(5, 2), 1, R(1, 3)), (), R(1, 2), R(5, 2)), ((0, 1, 1, 2), (0, 1), 1, 2), ((1, 2, 0, R(1, 2)), (0, R(1, 2)), 1, 2)):
    params = tuple(map(sp.nsimplify, params))
    l, t = sp.nsimplify(l), sp.nsimplify(t)
    for N in range(int(2 * t) + 1, 7):
        J = sum(params) - N
        if (2 * J) in range(-N - 1, -1):
            continue
        eqs, delta = ring(params, J, marks)
        place = sum(1 for x in marks if x <= l and (x - l) % 1 == 0)
        g = basis(eqs)
        rest = list(params)
        rest.remove(l)
        refl = tuple(rest) + (-l - 1,)
        sites = [l + 1 + k for k in range(int(t - l))]
        prod = sp.expand(delta(l, place) * interval(refl, J, sites) * interval(refl, J, [-s for s in reversed(sites)]))
        M, r = N - int(2 * l) - 1, int(2 * (t - l))
        c = sp.prod([(M - k) * (M + 2 * J + 1 - k) for k in range(r)])
        assert g.reduce(whole(sp.expand((c * delta(t, place) - prod) * 1)))[1] == 0
        count += 1
print(f"   {count} rings: the condition of the next spin is the one of the last spin times the two determinants, with the constant in the text")


# ------------------------------------------------------------------------------------------------ Theorem 1.3
print("Theorem 1.3: a = d + 1, all other spins")
hits, miss, cases = [], 0, 0
for a in range(2, 9):
    for b in range(0, 14):
        for c in range(b, 14):
            d = a - 2
            for j in range((a + b + c + d) % 2, a + b + c + d + 1, 2):
                ts = (a, b, c)
                if abs(d - j) > sum(ts):
                    continue
                n, w = len(words(ts, d - j)), number(ts, d, j)
                if n > 70 or w == 0:
                    continue
                X, Y = block(ts, half(d), d - j)
                K = common_kernel(ts, d, j, X, Y)
                deg = (b + c - j) // 2
                zero = c - b <= j <= b + c and values(Fr(b, 2), Fr(c, 2), max(deg, 1), Fr(a, 2))[deg] == 0
                assert K - w == (1 if zero else 0)
                cases += 1
                if zero:
                    hits.append((ts, d, j))
print(f"   {cases} cases: an exception exactly if pi_n(a) = 0; {len(hits)} exceptions")
tab, low = {}, []
for a in range(2, 46):
    for b in range(a + 1, 47):
        for c in range(b, 47):
            v = values(Fr(b, 2), Fr(c, 2), b, Fr(a, 2))
            for n in range(2, b + 1):
                if v[n] == 0:
                    key = ((a - b) % 2, (a - c) % 2)
                    tab[key] = tab.get(key, 0) + 1
                    h, sm = Fr(1), [Fr(0), Fr(0)]
                    s, J = Fr(b + c, 2), Fr(b + c, 2) - n
                    for r in range(n):
                        if r:
                            h *= Fr(r) * (b - r + 1) * (c - r + 1) * (b + c - r + 2) / (4 * (b + c - 2 * r + 1) * (b + c - 2 * r + 3))
                        sm[(n - r) % 2] += v[r] ** 2 / (h * (C(s - r) - C(J)))
                    k = Fr(a, 2) ** 2 * sm[1] / sm[0]
                    if k < C(Fr(a, 2)):
                        low.append(f"{label((a, b, c), a - 2, b + c - 2 * n)}  k = {k}")
print("   zeros with b <= c <= 23 by the kinds of b and c (0: the kind of a, 1: the other kind):", dict(sorted(tab.items())), " together", sum(tab.values()))
print("   with k < a(a+1):", low)
S, A = sp.symbols("S A")
g1 = (A ** 2 * (2 * S - 3) + S) / (3 * (2 * S - 1))
g2 = A ** 2 - g1
kk = 2 * (2 * S - 3) * (g1 / (6 * S - 6) + g2 / (2 * S - 4))
assert sp.simplify(kk - A * (A + 1) - ((A - 2) * S + 3) * ((5 * A + 1) * S - 6 * A) / (9 * (S - 2) * (S - 1))) == 0
H = sp.symbols("H")
a, b, c = 3 * H / 2, (3 * H ** 2 + 1) / 2, (27 * H ** 4 - 12 * H ** 2 + 2) / 2
assert sp.expand((2 * (b + c) - 3) * a ** 2 - 3 * b * c + b + c) == 0
print("   degree 3: the formula for k - a(a+1) and the infinite family are identities")


# ------------------------------------------------------------------------------------------------ Theorem 1.4
print("Theorem 1.4: the same level, four choices of the spin that is left out")
count = 0
list4 = [((a, b, c, d), j, Fr(a, 2) ** 2 * (C(Fr(b, 2)) + C(Fr(c, 2)) - C(Fr(j, 2)))) for (a, b, c), d, j in hits if a + b + c + d <= 30]
list4 += [((10, 12, 12, 4), 8, Fr(1008)), ((3, 4, 17, 1), 15, Fr(207, 4))]
for l, j, y0 in list4:
    out = []
    for i in (3, 0, 1, 2):
        d, ts = l[i], tuple(l[k] for k in range(4) if k != i)
        if abs(d - j) > sum(ts):
            out.append((1, 1, 1))
            continue
        X, Y, yy, g, x1, y1 = shape(ts, d, j, y0)
        w = states(ts, d, j)
        wx, wy = restrict(X, w), restrict(yy, w)
        out.append((g.shape[1], len(x1) - rank(np.vstack([x1, y1])), len(wx) - rank(np.vstack([wx, wy]))))
    assert out == [(5, 2, 1), (2, 1, 1), (1, 1, 1), (1, 1, 1)], (l, j, out)
    count += 1
print(f"   {count} exceptions: if d, a, b, c is left out, the generalised eigenspace has the dimension 5, 2, 1, 1, and the eigenspace 2, 1, 1, 1")


# ------------------------------------------------------------------------------------------------ Theorem 1.5
print("Theorem 1.5: powers of two")


def charpoly(l, J, sites, scale):
    """characteristic polynomial of scale times the operator at X = Y = 0 on the sites, integers, lowest degree first"""
    kap = C(J) - sum(map(C, l))
    p0, p1 = [], [1]
    last = None
    for s in sites:
        t = -scale * (2 * s ** 4 + kap * s * s)
        q = [Fr(0)] + list(p1)
        for i, x in enumerate(p1):
            q[i] -= t * x
        if last is not None:
            o = scale ** 2 * math.prod((last - x) * (s + x) for x in l)
            for i, x in enumerate(p0):
                q[i] -= o * x
        p0, p1, last = p1, q, s
    assert all(Fr(x).denominator == 1 for x in p1)
    return [int(x) for x in p1]


def nu(n):
    n, r = abs(int(n)), 0
    assert n
    while n % 2 == 0:
        n //= 2
        r += 1
    return r


x = sp.symbols("x")
res = lambda p, q: int(sp.resultant(sp.Poly(p[::-1], x), sp.Poly(q[::-1], x)))
der = lambda p: [i * c for i, c in enumerate(p)][1:]
count = 0
for d2 in range(0, 9):
    for g in range(1, 6):
        for _ in range(14):
            o = 1 - d2 % 2
            b2, e2, j = random.randrange(o, 30, 2), random.randrange(o, 30, 2), random.randrange(0, 20)
            d, b, e, J = Fr(d2, 2), Fr(b2, 2), Fr(e2, 2), Fr(j)
            a = d + g
            p = charpoly((a, b, e, d), J, [-d + i for i in range(d2 + 1)], 16)
            q = charpoly((a, b, e, d), J, [d + 1 + i for i in range(g)], 16)
            s = int(a + d)
            v = lambda r, u: 2 + nu(C(r) - C(u))
            assert nu(res(p, q)) == sum(v(r, u) for r in range(g, s + 1) for u in range(g))
            for f, rng in ((p, range(g, s + 1)), (q, range(g))):
                if len(f) > 2:
                    assert nu(res(f, der(f))) == 2 * sum(v(r, u) for r in rng for u in rng if u < r)
            count += 1
print(f"   {count} random cases: the powers of two in the resultant and in both discriminants are as stated")
example = charpoly((Fr(3), Fr(5, 2), Fr(7, 2), Fr(1)), Fr(4), [-1, 0, 1], 16), charpoly((Fr(3), Fr(5, 2), Fr(7, 2), Fr(1)), Fr(4), [2, 3], 16)
print("   example a, b, e; d; J = 3, 5/2, 7/2; 1; 4:", example, " resultant", res(*example), " power of two", nu(res(*example)))


# ------------------------------------------------------------------------------------------------ Theorem 1.6
print("Theorem 1.6: the largest spin is left out")


def solution_values(ts, d, j, X, Y, pts):
    """q(s) at the points (doubled) as polynomials in the commuting matrices X, Y for which the end conditions hold"""
    N = (sum(ts) + d - j) // 2
    c = conditions(ts, d, j, N, X, Y)
    p = [v * c.one % P for v in c.rows[N][:N + 2]] + [0 * c.one] * (N + 2 - len(c.rows[N][:N + 2]))
    p[N + 1], p[N] = (p[N + 1] - X) % P, (p[N] - Y) % P
    coef = [0 * c.one] * N + [c.one]
    for k in range(N + 1, 1, -1):
        r = k - 2
        q = p[k] * inv(c.rows[r][k]) % P
        coef[r] = (coef[r] - q) % P
        for i, v in enumerate(c.rows[r]):
            p[i] = (p[i] - v * q) % P
        p[r + 1], p[r] = (p[r + 1] + mm(q, X)) % P, (p[r] + mm(q, Y)) % P
    out = []
    for s in pts:
        v, h = 0 * c.one, half(s)
        for z in reversed(coef):
            v = (v * h + z) % P
        out.append(v)
    return out


count = two = lev = 0
while count < 160:
    l = sorted(random.randrange(1, 9) for _ in range(4))
    j = random.randrange(sum(l) % 2, min(sum(l), 8) + 1, 2)
    ts, d = tuple(l[:3]), l[3]
    if abs(d - j) > sum(ts) or number(ts, d, j) == 0 or len(words(ts, d - j)) > 60:
        continue
    X, Y = block(ts, half(d), d - j)
    w = states(ts, d, j)
    wx, wy = restrict(X, w), restrict(Y, w)
    full = len(wx) - rank(np.vstack(solution_values(ts, d, j, wx, wy, range(-d, d + 1, 2))))      # levels at which q vanishes on the grid of d
    onept = len(wx) - rank(solution_values(ts, d, j, wx, wy, [d])[0])                              # ... at d
    c = conditions(ts, d, j, (sum(ts) + d - j) // 2, X, Y)
    f = c.ends() + c.listed(tuple(ts) + (d,))
    f = [z for z in f if z.any()]
    if f:
        sq = len(X) - rank(np.vstack([mm(p, q) for i, p in enumerate(f) for q in f[i:]]))
        cu = len(X) - rank(np.vstack([mm(mm(p, q), r) for p in f for q in f for r in f]))
    else:
        sq = cu = len(X)
    assert sq == cu == w.shape[1] + full
    count, two, lev = count + 1, two + full, lev + w.shape[1]
    assert onept >= full
print(f"   {count} vertices with {lev} levels: at {two} levels q vanishes on the grid of the largest spin, and exactly there the generalised eigenspace has the dimension two, otherwise one")


# ------------------------------------------------------------------------------------------------ Theorem 1.7
print("Theorem 1.7: c = a + 1 and a spin b of the other kind between d and a")


def det(b, d, J, g):
    """the determinant D_g by the recurrence"""
    G = C(b) + C(d) - C(J)
    p, q = 0, 1
    for k in range(1, g + 1):
        p, q = q, (G - 2 * (d + k) ** 2) * q + (k - 1) * (b - d - k + 1) * (b + d + k) * (2 * d + k) * p
    return q


def moment(g, u, v, u1, v1):
    rf = lambda z, n: math.prod((z + i for i in range(n)), start=Fr(1))
    return sum((-1) ** i * math.comb(g, i) * rf(u, g - i) * rf(v, g - i) * rf(u1, i) * rf(v1, i) for i in range(g + 1))


count = 0
for d2 in range(0, 9):
    for g in range(1, 9):
        for e2 in range(1, 2 * g, 2):
            for n in range(0, d2 + 1):
                d = Fr(d2, 2)
                b = d + Fr(e2, 2)
                J = b + d - n
                assert det(b, d, J, g) == moment(g, b + d - J + 1, b - d - g, J + 1, J - b + d + 1)
                count += 1
print(f"   {count} determinants agree with the polynomial D_g")


def kernel_data(d, g, b, J):
    """left times right null vector over c^2 - j^2, sums s0, s1, and k"""
    G, c = C(b) + C(d) - C(J), d + g + 1
    f, D = [Fr(1)], [Fr(1)]
    for i in range(1, g):
        D.append(det(b, d, J, i))
    num = [Fr(1)]
    for i in range(1, g):            # products of left and right entries: (-1)^i D_i^2 / (rho_1^2 ... rho_i^2)
        rho = i * (b - d - i) * (b + d + i + 1) * (2 * d + i + 1)
        num.append(num[-1] * -1 / rho)
    w = [num[i] * D[i] ** 2 / (c * c - (d + 1 + i) ** 2) for i in range(g)]
    s0, s1 = sum(w), sum((d + 1 + i) * w[i] for i in range(g))
    return s0, s1, c * s1 / s0 if s0 else None, c


mod = 2147483629
total = 0
for g, dmax in [(2, 6000), (3, 3000), (4, 3000), (5, 2000), (6, 2000), (7, 1500), (8, 1500)] + [(g, 400) for g in range(9, 41)]:
    for e2 in range(1, 2 * g, 2):
        for d2 in range(0, dmax + 1):
            n = np.arange(0, d2 + 1, dtype=np.int64)
            b2 = d2 + e2
            J2 = b2 + d2 - 2 * n
            G4 = (b2 * (b2 + 2) + d2 * (d2 + 2) - J2 * (J2 + 2)) % mod
            p, q = np.zeros(d2 + 1, dtype=np.int64), np.ones(d2 + 1, dtype=np.int64)
            for k in range(1, g + 1):
                z = (k - 1) * (b2 - d2 - 2 * k + 2) * (b2 + d2 + 2 * k) * (d2 + k) * 4 % mod
                p, q = q, ((G4 - 2 * (d2 + 2 * k) ** 2) % mod * q + z * p) % mod
            for i in np.nonzero(q == 0)[0]:
                d, b = Fr(d2, 2), Fr(b2, 2)
                J = b + d - int(i)
                if det(b, d, J, g) == 0:
                    s0, s1, k, c = kernel_data(d, g, b, J)
                    print(f"   zero: g = {g}, a, b, c; d; J = {d + g}, {b}, {d + g + 1}; {d}; {J}  sigma1/sigma0 = {s1 / s0}  k = {k}  dimension five: {s0 * (s1 + c * s0) != 0}")
            total += d2 + 1
print(f"   search over {total} cases: 2d <= 6000 for g = 2, 3000 for g = 3, 4, 2000 for g = 5, 6, 1500 for g = 7, 8 and 400 for 9 <= g <= 40")
d = Fr(26109)
s0, s1, k, c = kernel_data(d, 2, d + Fr(3, 2), Fr(207, 2))
assert det(d + Fr(3, 2), d, Fr(207, 2), 2) == 0 and s0 * (s1 + c * s0) != 0
print(f"   second zero for g = 2: d = 26109, J = 207/2: the determinant is zero, sigma1/sigma0 = {s1 / s0}, k = {k}")
pts = [h for h in range(0, 10 ** 6) if math.isqrt(v := 32 * h ** 4 - 40 * h * h + 9) ** 2 == v]
print("   integers 0 <= h < 10^6 with 32h^4 - 40h^2 + 9 a square:", pts)
ts, d2, j2 = (17, 16, 19), 13, 3
X, Y, yy, g, x1, y1 = shape(ts, d2, j2, Fr(42237, 4))
w, K = states(ts, d2, j2), common_kernel(ts, d2, j2, X, Y)
assert (len(X), K, w.shape[1], g.shape[1]) == (225, 56, 55, 5) and not ((mm(y1, y1) + 67 * mm(x1, x1)) % P).any()
assert rank(np.hstack([w, mm(mm(X, yy), g)])) == w.shape[1]
print("   matrices for", label(ts, d2, j2), ": dimensions", len(X), K, w.shape[1], " y^2 = -67 x^2, and the true state is xyv")
