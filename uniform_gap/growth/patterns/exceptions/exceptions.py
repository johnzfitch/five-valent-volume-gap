"""Numbers for the paper "One State Too Many".

The matrices are built from spin matrices, in the basis of monomials x^(2j-r) y^r, with entries modulo the prime
134217689. Everything about polynomials, random variables and the numbers k uses exact fractions. Spins are doubled
in the code, except where a function says something else. A case is written as a, b, c; d; J.
Needs numpy and sympy. Run: python exceptions.py > exceptions.txt
"""
import itertools, math, random
from fractions import Fraction as Fr
import numpy as np
import sympy as sp

P = 134217689
HALF = pow(2, -1, P)
random.seed(5)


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


# ------------------------------------------------------------------------------------------------ Lemma 2.1
print("Lemma 2.1: one more spin. Rings by Groebner bases modulo the prime 32003")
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


R = sp.Rational
count = 0
for params, J, marks, l in (
        ((1, 2, R(7, 3), R(5, 7)), None, (), 1), ((1, 1, R(7, 3), R(5, 7)), None, (1,), 1), ((R(1, 2), 1, 1, R(5, 7)), None, (R(1, 2), 1), 1),
        ((1, 2, 2, -2), None, (), 1), ((1, 2, 2, -2), None, (1,), 2), ((1, 2, 3, -1), None, (), 1), ((R(1, 2), R(3, 2), 2, R(-1, 3)), None, (R(1, 2),), R(3, 2)),
        ((1, 1, 1, 1), None, (1, 1), 1), ((0, 1, 1, 2), None, (0, 1), 1), ((R(1, 2), R(1, 2), 1, 1), None, (R(1, 2), 1), R(1, 2)), ((1, 2, -3, 2), None, (1,), 2)):
    params = tuple(map(sp.nsimplify, params))
    for N in range(int(2 * l) + 1, 7):
        J = sum(params) - N
        if (2 * J) in range(-N - 1, -1):
            continue
        l = sp.nsimplify(l)
        eqs, delta = ring(params, J, marks)
        place = sum(1 for x in marks if x <= l and (x - l) % 1 == 0)
        g = basis(eqs)
        dl = delta(l, place)
        rest = list(params)
        rest.remove(l)
        small, _ = ring(tuple(rest) + (-l - 1,), J, marks)
        for e in small:                                     # the conditions of the reflected problem annihilate the new one
            assert g.reduce(whole(sp.expand(dl * e)))[1] == 0
        a, b, c = size(g), size(basis(eqs + [dl])) if dl != 0 else size(g), size(basis(small))
        ser = sp.Poly(sp.prod([1 - u0 ** int(2 * x + 1) for x in marks]) * sum(sp.binomial(k + 2, 2) * u0 ** k for k in range(N + 1)), u0)
        assert a == ser.coeff_monomial(u0 ** N) and a == b + c
        count += 1
print(f"   {count} rings: the reflected conditions annihilate the new condition, and the dimensions add up")

# ------------------------------------------------------------------------------------------------ Theorem 1.1
count = pol = some = 0
for ts in itertools.combinations_with_replacement(range(1, 7), 3):
    for d in range(0, 7):
        for j in range((sum(ts) + d) % 2, sum(ts) + d + 1, 2):
            m = d - j
            if abs(m) > sum(ts) or len(words(ts, m)) > 40 or number(ts, d, j) == 0:
                continue
            X, Y = block(ts, half(d), m)
            w = states(ts, d, j)
            assert w.shape[1] == number(ts, d, j)
            N = (sum(ts) + d - j) // 2
            c = conditions(ts, d, j, N, X, Y)
            assert not any(x.any() for x in c.ends() + c.listed(ts))
            M = N - d - 1
            if M < 0:
                assert w.shape[1] == len(X)
            else:
                e = conditions(ts, -d - 2, j, M, X, Y)
                gens = e.ends() + e.listed(ts)
                im = np.hstack(gens)
                assert rank(im) == w.shape[1] == rank(np.hstack([im, w]))
                mix = sum(random.randrange(P) * x for x in gens) % P
                pol += rank(mix) == w.shape[1]
                some += 1
            count += 1
print(f"Theorem 1.1: the images of the reflected conditions span the true states in {count} spaces; in {some} of them W is smaller than V[m], and there one random combination of the conditions was enough in {pol}")


# ------------------------------------------------------------------------------------------------ Theorem 1.2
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


def kvalue(a, b, c, J):
    """k = a alpha / beta of Theorem 1.2, or None if p(a) is not zero"""
    n = int(b + c - J)
    v = values(b, c, n, a)
    if v[n] != 0:
        return None
    C = lambda x: x * (x + 1)
    h, sums = Fr(1), [Fr(0), Fr(0)]
    for r in range(n):
        if r:
            h *= Fr(r) * (2 * b - r + 1) * (2 * c - r + 1) * (2 * b + 2 * c - r + 2) / (4 * (2 * b + 2 * c - 2 * r + 1) * (2 * b + 2 * c - 2 * r + 3))
        sums[(n - r) % 2] += v[r] ** 2 / (h * (C(b + c - r) - C(J)))
    return a * a * sums[1] / sums[0]


def shape(ts, d, j, y0):
    """at X = 0, Y = y0: dimension of V[m], of W, of the generalised and of the joint eigenspace, and a check of the algebra"""
    X, Y = block(ts, half(d), d - j)
    y = (Y - int(y0.numerator) * inv(y0.denominator) * np.eye(len(Y), dtype=np.int64)) % P
    g = local(X, y)
    x1, y1 = (restrict(X, g), restrict(y, g)) if g.shape[1] else (None, None)
    return X, Y, y, g, x1, y1


print("Theorem 1.2: d = a - 1")
hits = miss = 0
table = []
for a2 in range(2, 9):
    for b2 in range(1, 15):
        for c2 in range(b2, 15):
            for j2 in range(c2 - b2, b2 + c2 + 1, 2):
                a, b, c, J = (Fr(x, 2) for x in (a2, b2, c2, j2))
                n = int(b + c - J)
                k = kvalue(a, b, c, J) if n >= 1 else None
                if k is not None:
                    table.append((a2, b2, c2, j2, k))
for a2, b2, c2, j2 in ((2, 5, 16, 17), (2, 13, 16, 21), (3, 4, 17, 15), (3, 12, 17, 15), (2, 19, 24, 31), (4, 7, 26, 27), (4, 36, 28, 60), (4, 23, 26, 35), (3, 10, 33, 29)):
    a, b, c, J = (Fr(x, 2) for x in (a2, b2, c2, j2))
    k = kvalue(a, b, c, J)
    assert k is not None
    if (a2, b2, c2, j2, k) not in table:
        table.append((a2, b2, c2, j2, k))
C2 = lambda x: Fr(x * (x + 2), 4)
outside = 0
for a2, b2, c2, j2, k in table:
    ts, d = (a2, b2, c2), a2 - 2
    assert a2 < min(b2, c2) and k > 0
    y0 = Fr(a2 * a2, 4) * (C2(b2) + C2(c2) - C2(j2))
    X, Y, y, g, x1, y1 = shape(ts, d, j2, y0)
    w = states(ts, d, j2)
    kk = k.numerator * inv(k.denominator) % P
    assert g.shape[1] == 5 and len(x1) - rank(np.vstack([x1, y1])) == 2
    assert not ((mm(y1, y1) + kk * mm(x1, x1)) % P).any() and rank(mm(x1, y1)) == 1 == rank(mm(x1, x1))
    assert rank(np.hstack([w, mm(mm(X, y), g)])) == w.shape[1] < rank(np.hstack([w, mm(mm(X, X), g)]))
    same = all((x - a2) % 2 == 0 for x in (b2, c2))
    if same:
        assert Fr(a2 * (a2 + 2), 4) <= k <= Fr(a2 * min(b2, c2), 4)
    big = [x for x in (b2, c2) if (x - a2) % 2 == 0]
    if not same and not any(other >= x - 1 for x, other in ((b2, c2), (c2, b2)) if (x - a2) % 2 == 0):
        outside += 1
    hits += 1
print(f"   zeros p(a) = 0: {hits} cases, all with dimension 5 and two eigenstates, k as in (1.11), XY gives the state; {outside} of them do not satisfy (1.13)")
for a2, b2, c2, j2, k in sorted(table, key=lambda x: (x[0], x[3]))[:12] + [x for x in table if x[:4] in ((3, 4, 17, 15), (3, 12, 17, 15), (4, 7, 26, 27))]:
    print("     ", label((a2, b2, c2), a2 - 2, j2), " k =", k)
for a2 in range(2, 6):
    for b2 in range(1, 8):
        for c2 in range(b2, 8):
            for j2 in range(c2 - b2, b2 + c2 + 1, 2):
                a, b, c, J = (Fr(x, 2) for x in (a2, b2, c2, j2))
                n = int(b + c - J)
                if abs(a2 - 2 - j2) > a2 + b2 + c2 or values(b, c, max(n, 1), a)[n] == 0:
                    continue
                y0 = Fr(a2 * a2, 4) * (C2(b2) + C2(c2) - C2(j2))
                X, Y, y, g, x1, y1 = shape((a2, b2, c2), a2 - 2, j2, y0)
                if g.shape[1]:
                    assert g.shape[1] <= 2 and len(x1) - rank(np.vstack([x1, y1])) == 1
                miss += 1
print(f"   p(a) not zero: {miss} cases, dimension at most 2 and at most one eigenstate at this pair")
count = 0
for a2 in range(3, 40):
    a = Fr(a2, 2)
    for f in sp.divisors(a2 * a2 * (a2 * a2 - 1)):
        f2 = a2 * a2 * (a2 * a2 - 1) // f
        b, c = (Fr(x, 2) + 2 * a * a for x in (f, f2))           # (2b - 4a^2)(2c - 4a^2) = 4a^2 (4a^2 - 1)
        if f > f2 or (2 * b).denominator != 1 or (2 * c).denominator != 1:
            continue
        assert (b - 2 * a * a) * (c - 2 * a * a) == a * a * (4 * a * a - 1)
        k = kvalue(a, b, c, b + c - 2)
        assert k == a * a * (2 * (b + c) - 1) / (b + c - 1)
        count += 1
print(f"   n = 2: {count} solutions of (1.12), with k = a^2 (2b+2c-1)/(b+c-1)")


# ------------------------------------------------------------------------------------------------ Theorem 1.3
def spins_of(x):
    return Fr(x, 2)


def chain_solution(a, b, c, d, J, Y):
    """the monic solution q of Baxter's equation of degree N at X = 0, or None; true spins"""
    N = int(a + b + c + d - J)
    l = (a, b, c, d)
    C = lambda x: x * (x + 1)
    kap = C(J) - sum(map(C, l))
    el = [Fr(1)]
    for x in l:
        el = [(el[i] if i < len(el) else 0) + (el[i - 1] * x if i else 0) for i in range(len(el) + 1)]
    # P_+(s) = sum el[i] s^(4-i)
    def im(r):
        out = [Fr(0)] * (r + 5)
        for k in range(r + 1):
            e = math.comb(r, k)
            for i in range(5):
                out[4 - i + k] += el[i] * e * ((-1) ** (r - k) + (-1) ** i)
        out[r + 4] -= 2
        out[r + 2] -= kap
        out[r] -= Y
        return out
    q = [Fr(0)] * (N + 1)
    q[N] = Fr(1)
    rest = im(N) + [Fr(0)] * 2
    for r in range(N - 1, -1, -1):
        lead = Fr(N - r) * (N + 2 * J + 1 - r)
        q[r] = -rest[r + 2] / lead
        for i, x in enumerate(im(r)):
            rest[i] += q[r] * x
    return q if not any(rest) else None


def tri(ent, sites):
    return sp.Matrix(len(sites), len(sites), lambda i, k: ent(sites[i], sites[k]))


def middle(a, b, c, d, J, Y):
    """everything that Theorem 1.3 and Proposition 4.6 need, at X = 0: q, det M, sigma_0, sigma_1, beta"""
    q = chain_solution(a, b, c, d, J, Y)
    if q is None:
        return None
    C = lambda x: x * (x + 1)
    tau = lambda s: 2 * s ** 4 + (C(J) - C(a) - C(b) - C(c) - C(d)) * s * s + Y
    up = lambda s: (s + a) * (s + b) * (s + c) * (s - d - 1)
    ent = lambda i, k: sp.Rational(*((-tau(i)).as_integer_ratio())) if i == k else sp.Rational(*(up(i).as_integer_ratio())) if k == i - 1 else sp.Rational(*(up(-i).as_integer_ratio())) if k == i + 1 else 0
    I = [d + 1 + i for i in range(int(a - d))]
    M = tri(ent, I)
    zero = [ev(q, -a + i) == 0 for i in range(int(2 * a) + 1)]
    res = dict(q=q, divides=all(zero), next=ev(q, a + 1), det=M.det())
    if res["divides"] and res["det"] == 0:
        r, l = M.nullspace(), M.T.nullspace()
        assert len(r) == len(l) == 1
        s0_ = sum(x * y for x, y in zip(r[0], l[0]))
        s1_ = sum(sp.Rational(*(j.as_integer_ratio())) * x * y for j, x, y in zip(I, r[0], l[0]))
        H = [a + 1 + i for i in range(int(c - a))]
        Zd = lambda s: math.prod([s - (-d + i) for i in range(int(2 * d) + 1)])
        w, wp = Fr(1), []
        for j in H:
            wp.append(w * (ev(q, j) / Zd(j)) ** 2)
            if j != c:
                w = w * up(-j) / up(j + 1)
                assert w > 0
        beta = sum(j * x for j, x in zip(H, wp)) / sum(wp)
        res.update(s0=Fr(int(s0_.p), int(s0_.q)), s1=Fr(int(s1_.p), int(s1_.q)), beta=beta)
    return res


print("Theorem 1.3: three intervals")
known = ((2, 10, 6, 0, 12, "0"), (2, 7, 8, 0, 11, "0"), (3, 7, 5, 1, 6, "225/8"), (3, 11, 9, 1, 10, "549/8"), (4, 6, 6, 2, 4, "72"), (4, 12, 8, 2, 8, "168"),
         (4, 11, 10, 2, 15, "8"), (6, 7, 8, 4, 3, "288"), (6, 12, 8, 4, 10, "288"), (7, 11, 9, 5, 8, "3969/8"), (8, 11, 10, 6, 7, "800"), (10, 12, 12, 4, 8, "1008"),
         (10, 12, 12, 8, 6, "1800"))
for a2, b2, c2, d2, j2, y in known:
    y0 = Fr(y)
    a, b, c, d, J = (Fr(x, 2) for x in (a2, b2, c2, d2, j2))
    r = middle(a, b, c, d, J, y0)
    assert r["divides"] and r["next"] != 0 and r["det"] == 0
    k = r["beta"] * r["s1"] / r["s0"]
    assert r["s0"] * (r["s1"] + r["beta"] * r["s0"]) != 0
    ts = (a2, b2, c2)
    X, Y, yy, g, x1, y1 = shape(ts, d2, j2, y0)
    w = states(ts, d2, j2)
    kk = k.numerator * inv(k.denominator) % P
    assert g.shape[1] == 5 and len(x1) - rank(np.vstack([x1, y1])) == 2
    assert not ((mm(y1, y1) + kk * mm(x1, x1)) % P).any() and rank(np.hstack([w, mm(mm(X, yy), g)])) == w.shape[1]
    K = common_kernel(ts, d2, j2, X, Y)
    assert K == w.shape[1] + 1
    if a2 == d2 + 2:
        assert k == kvalue(a, b, c, J)
    print("   ", label(ts, d2, j2), " Y =", y, " k =", k, " dimensions", len(X), K, w.shape[1])

count = two = 0
for ts in itertools.combinations_with_replacement(range(1, 7), 3):
    for d in range(0, 5):
        big = sorted(t for t in ts if t > d and (t - d) % 2 == 0)
        if len(big) < 2:
            continue
        for j in range((sum(ts) + d) % 2, sum(ts) + d + 1, 2):
            n = number(ts, d, j)
            if n == 0 or abs(d - j) > sum(ts) or len(words(ts, d - j)) > 48:
                continue
            X, Y = block(ts, half(d), d - j)
            K = common_kernel(ts, d, j, X, Y)
            count += 1
            if K > n:
                two += 1
                assert any(sorted(ts) == sorted(x[:3]) and (d, j) == x[3:5] for x in known)
ts, d2, j2 = (17, 16, 19), 13, 3                                # b < c - 1/2 and g = 2, outside the hypotheses
X, Y, yy, g, x1, y1 = shape(ts, d2, j2, Fr(42237, 4))
w, K = states(ts, d2, j2), common_kernel(ts, d2, j2, X, Y)
assert (len(X), K, w.shape[1], g.shape[1]) == (225, 56, 55, 5) and not ((mm(y1, y1) + 67 * mm(x1, x1)) % P).any()
assert rank(np.hstack([w, mm(mm(X, yy), g)])) == w.shape[1]
print("   outside the hypotheses, with g = 2:", label(ts, d2, j2), " Y = 42237/4  k = 67  dimensions", len(X), K, w.shape[1])
print(f"   all cases with outer spins up to 3, d up to 2 and two larger spins of the same kind as d: {count}, exceptions {two}")

# ------------------------------------------------------------------------------------------------ Theorem 1.4
print("Theorem 1.4: c = a + 1")


def rise(x, n):
    v = Fr(1)
    for i in range(n):
        v *= x + i
    return v


def moment(g, u, v, r, s):
    """the mean of (U V - R S)^g for gamma variables with these shapes"""
    return sum((-1) ** i * math.comb(g, i) * rise(u, g - i) * rise(v, g - i) * rise(r, i) * rise(s, i) for i in range(g + 1))


def hahn(g, u, v, r, s):
    """g! times the continuous Hahn polynomial of degree g at 0 with the parameters r, s, u, v, without the factor i^g"""
    t = Fr(1)
    tot = Fr(0)
    for i in range(g + 1):
        tot += t
        t = t * (i - g) * (g + r + s + u + v - 1 + i) * (r + i) / ((r + u + i) * (r + v + i) * (i + 1))
    return rise(r + u, g) * rise(r + v, g) * tot


def dets(b, d, J, g):
    C = lambda x: x * (x + 1)
    K = C(b) + C(d) - C(J)
    D = [Fr(1)]
    for k in range(1, g + 1):
        D.append((K - 2 * (d + k) ** 2) * D[-1] + ((k - 1) * (b - d - k + 1) * (b + d + k) * (2 * d + k) * D[-2] if k > 1 else 0))
    return D


count = zeros = exch = 0
other = []
ratio = 0
TOP = 120
for b2 in range(1, TOP + 1):
    for d2 in range(0, b2 - 2):
        for j2 in range(b2 - d2, b2 + d2 + 1, 2):
            b, d, J = Fr(b2, 2), Fr(d2, 2), Fr(j2, 2)
            # integers: 4^k D_k with doubled spins
            K4 = b2 * (b2 + 2) + d2 * (d2 + 2) - j2 * (j2 + 2)
            D = [1]
            k = 0
            last = None
            while d2 + 2 * (k + 1) + 2 <= b2 + 1:                 # c = d + g + 1 at most b + 1/2
                k += 1
                x = (K4 - 2 * (d2 + 2 * k) ** 2) * D[-1]
                if k > 1:
                    x += 2 * (k - 1) * (b2 - d2 - 2 * k + 2) * (b2 + d2 + 2 * k) * 2 * (d2 + k) * 1 * D[-2]
                D.append(x)
                g = k
                if b2 <= 16:
                    u, v, r, s = b + d - J + 1, b - d - g, J - b + d + 1, J + 1
                    assert Fr(x, 4 ** g) == moment(g, u, v, r, s) == hahn(g, u, v, r, s) == dets(b, d, J, g)[-1]
                    count += 1
                if x == 0:
                    zeros += 1
                    assert g % 2 == 1
                    u, v, r, s = b + d - J + 1, b - d - g, J - b + d + 1, J + 1
                    if sorted((u, v)) == sorted((r, s)):
                        exch += 1
                        rr = b - d - g - 1
                        assert (d, J) == ((g + 1 + 3 * rr) / 2, g + 1 + 2 * rr)
                    else:
                        other.append((g, d2 + 2 * g, b2, d2 + 2 * g + 2, d2, j2))
                    # Theorem 1.4, the last part, and the identity (6.2)
                    DD = dets(b, d, J, g)
                    m = b - d - 1
                    lam = lambda i: i * (b - d - i) * (2 * d + i + 1) * (b + d + i + 1)
                    vv, pr = [Fr(1)], Fr(1)
                    for i in range(1, g):
                        pr *= lam(i)
                        vv.append(DD[i] ** 2 / pr)
                    c = d + g + 1
                    s0_ = sum((-1) ** i * vv[i] / (c * c - (d + 1 + i) ** 2) for i in range(g))
                    s1_ = sum((-1) ** i * (d + 1 + i) * vv[i] / (c * c - (d + 1 + i) ** 2) for i in range(g))
                    assert c * s0_ > abs(s1_) > 0
                    ratio += d + 1 <= s1_ / s0_ <= d + g
                    fall = lambda x, n: math.prod([x - i for i in range(n)]) if n else Fr(1)
                    if g <= 15:
                        PP = [sum((-1) ** i * math.comb(k, i) * rise(b + d - J + 1, k - i) * rise(J - b + d + 1, i) * rise(J + 1, i) / fall(m, i) for i in range(k + 1)) / rise(2 * d + 2, k) for k in range(g)]
                        QQ = [sum((-1) ** i * math.comb(k, i) * rise(b + d - J + 1, k - i) * rise(J + 1, i) * rise(J - b + d + 1, i) / fall(m, i) for i in range(k + 1)) / rise(b + d + 2, k) for k in range(g)]
                        for k_ in range(g):
                            assert math.comb(g - 1, k_) * PP[k_] * QQ[k_] * fall(m, k_) / fall(Fr(g - 1), k_) == vv[k_]
print(f"   the determinant, the moment and the Hahn polynomial agree in {count} cases")
print(f"   b up to {TOP // 2}: {zeros} zeros, all with odd g; {exch} of them have equal pairs of shapes, as in (1.22); d+1 <= sigma_1/sigma_0 <= a in {ratio}")
print(f"   the others: {sum(1 for x in other if x[0] == 1)} with g = 1, and with g > 1")
for g, a2, b2, c2, d2, j2 in other:
    a, b, c, d, J = (Fr(x, 2) for x in (a2, b2, c2, d2, j2))
    if g == 1:
        continue
    print("     ", g, ":", label((a2, b2, c2), d2, j2), " shapes", *(str(x) for x in (b + d - J + 1, b - c + 1, J - b + d + 1, J + 1)))

# ------------------------------------------------------------------------------------------------ Theorem 1.5
print("Theorem 1.5: near the exchange")
a_, b_, k_, w_ = sp.symbols("a b k w")
g_ = 2 * k_ + 1


def theta(x):
    return sp.expand(w_ * sp.diff(x, w_))


def step(vec, c, sign):
    """(theta + c)(alpha f + beta theta f) for f(sign w), where theta^2 f = (sign/w - a - b) theta f - a b f"""
    al, be = vec
    return sp.expand(theta(al) - a_ * b_ * be + c * al), sp.expand(al + theta(be) + be * (sign / w_ - a_ - b_) + c * be)


def coefficient(left, right):
    """[w^(2k+1)] of (alpha f + beta theta f)(w) (alpha' f + beta' theta f)(-w), divided by S_2k, as a rational function of k"""
    def S(j):                                   # coefficient of w^(2k+j) in f(w) f(-w), divided by S_2k
        if j % 2:
            return sp.Integer(0)
        r, i = sp.Integer(1), 0
        q = lambda x: (a_ + x) * (b_ + x) * (a_ + b_ + 2 * x) * (a_ + b_ + 2 * x + 1) / ((a_ + b_ + x) * (x + 1))
        while i < j:
            r, i = r * q(k_ + sp.Rational(i, 2)), i + 2
        while i > j:
            i -= 2
            r = r / q(k_ + sp.Rational(i, 2))
        return r
    T = lambda j: sp.Integer(0) if j % 2 == 0 else (2 * k_ + j + 1) * S(j + 1) / (2 * k_ + j + a_ + b_)
    tS = lambda j: (2 * k_ + j) * S(j)
    RR = lambda j: ((2 * k_ + j) ** 2 * S(j) - T(j + 1) + (a_ + b_) * tS(j) + 2 * a_ * b_ * S(j)) / 2 if j % 2 == 0 else sp.Integer(0)
    total = sp.Integer(0)
    for x, kind in ((left[0] * right[0], "S"), (left[0] * right[1], "fp"), (left[1] * right[0], "pf"), (left[1] * right[1], "pp")):
        for term in sp.Add.make_args(sp.expand(x)):
            if term == 0:
                continue
            c, e = term.as_coeff_exponent(w_)
            j = 1 - int(e)
            val = {"S": S(j), "pf": (tS(j) + T(j)) / 2, "fp": (tS(j) - T(j)) / 2, "pp": RR(j)}[kind]
            total += c * val
    return sp.factor(sp.together(total))


f0 = (sp.Integer(1), sp.Integer(0))
left = tuple(x / b_ for x in step(f0, b_, 1))
right = f0
for i in range(3):
    right = step(right, a_ + i, -1)
right = tuple(x / (a_ * (a_ + 1) * (a_ + 2)) for x in right)
# D_g / g! = [w^g] of 2F0(u,v;w) 2F0(v-1,u+3;-w) with u = a, v = b + 1
got = coefficient(left, right)
U, V = a_, b_ + 1
cubic = U ** 3 - 2 * U ** 2 * V + 5 * U ** 2 - 3 * U * V ** 2 - (2 * g_ - 1) * U * V + (2 * g_ + 4) * U - (2 * g_ + 4) * V ** 2 - (g_ - 3) * (g_ + 2) * V + (g_ - 1) * (g_ + 2)
# (1/k!) (v)_k (u+3)_(k-1) (u+v+k+1)_(k-1) divided by S_2k = (a)_k (b)_k (a+b+k)_k / k!
# the right side of (1.23) is divided by S_2k = (a)_k (b)_k (a+b+k)_k / k!, where
# (u+3)_(k-1) / (a)_k = (a+k)(a+k+1) / (a (a+1)(a+2)); (a+b+k+2)_(k-1) / (a+b+k)_k = 1 / ((a+b+k)(a+b+k+1)) * (a+b+2k)
want = (b_ + k_) / b_ * (a_ + k_) * (a_ + k_ + 1) / (a_ * (a_ + 1) * (a_ + 2)) * (a_ + b_ + 2 * k_) / ((a_ + b_ + k_) * (a_ + b_ + k_ + 1)) * cubic
assert sp.simplify(got - want) == 0
print("   the closed form holds for all odd g, as an identity of rational functions in u, v, g")
assert sp.expand(cubic.subs(k_, (a_ - 2 * V + 3) / 2) - (a_ + 2) * (a_ ** 2 - 5 * a_ * V + 3 * V ** 2 + 6 * a_ - 12 * V + 9)) == 0
assert sp.expand(cubic.subs(k_, (a_ - 2 * V) / 2) - a_ * (a_ ** 2 - 5 * a_ * V + 3 * V ** 2 + 8 * a_ - 10 * V + 9)) == 0


def family(kind, top):
    """odd g > 1 and shapes (u, v, r, s) in the two families"""
    for v in range(1, top):
        t = 13 * v * v - 12 * v if kind == 0 else 13 * v * v - 40 * v + 28
        y = math.isqrt(t) if t >= 0 else -1
        if y < 0 or y * y != t:
            continue
        for sgn in (1, -1):
            w = (5 * v - 6 if kind == 0 else 5 * v - 8) + sgn * y
            if w % 2 or w <= 0:
                continue
            u = w // 2
            g = u - 2 * v + 4 if kind == 0 else u - 2 * v + 1
            if g > 1 and g % 2 and v > 1:
                yield g, ((u, v, v - 1, u + 3) if kind == 0 else (u + 3, v - 1, v, u))


def outer(g, u, v, r, s):
    d, J = Fr(u + r, 2) - 1, Fr(s - 1)
    return d + g, J + Fr(u - r, 2), d + g + 1, d, J


for kind in (0, 1):
    print("   family", kind + 1)
    for g, sh in family(kind, 10 ** 6):
        a, b, c, d, J = outer(g, *sh)
        assert b >= c and d >= 0 and b - d <= J <= b + d and g == a - d
        assert sh == (b + d - J + 1, b - c + 1, J - b + d + 1, J + 1)
        if g < 1500:
            assert moment(g, *sh) == 0 == dets(b, d, J, g)[-1]
        print("      g =", g, "shapes", *sh, " ", label(tuple(int(2 * x) for x in (a, b, c)), int(2 * d), int(2 * J)), "" if g < 1500 else "(not computed)")

# all zeros with g > 1 and spins b up to 165, in integers; irregular ones only
irregular, total = [], 0
for b2 in range(1, 331):
    for d2 in range(0, b2 - 2):
        lim = (b2 - 1 - d2) // 2
        if lim < 3:
            continue
        for j2 in range(b2 - d2, b2 + d2 + 1, 2):
            K4 = b2 * (b2 + 2) + d2 * (d2 + 2) - j2 * (j2 + 2)
            p0, p1 = 1, K4 - 2 * (d2 + 2) ** 2
            for g in range(2, lim + 1):
                p0, p1 = p1, (K4 - 2 * (d2 + 2 * g) ** 2) * p1 + 4 * (g - 1) * (b2 - d2 - 2 * g + 2) * (b2 + d2 + 2 * g) * (d2 + g) * p0
                if p1 == 0:
                    total += 1
                    sh = [Fr(x, 2) for x in (b2 + d2 - j2 + 2, b2 - d2 - 2 * g, j2 - b2 + d2 + 2, j2 + 2)]
                    if sorted(sh[:2]) != sorted(sh[2:]):
                        irregular.append((g, *sh))
fam = {(g, *map(Fr, sh)) for kind in (0, 1) for g, sh in family(kind, 400)}
print(f"   b up to 165 and g > 1: {total} zeros, {len(irregular)} without equal pairs of shapes:")
for x in irregular:
    print("      g =", x[0], "shapes", *map(str, x[1:]), " in a family" if x in fam else "")
