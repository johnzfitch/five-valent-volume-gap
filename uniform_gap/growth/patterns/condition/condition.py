"""Numbers for the paper "The Last Condition".

All operators are built from spin matrices, in the basis of monomials x^(2j-r) y^r. The matrices have entries modulo
the prime 134217689. A wrong identity between matrices with small rational entries would pass such a test only by a
rare accident. The last part repeats some cases with exact fractions. Spins are doubled in the code. A case is
written as a, b, c; d; J. Needs numpy and sympy. Run: python condition.py > condition.txt
"""
import itertools, math, random
from fractions import Fraction
import numpy as np
import sympy as sp

P = 134217689
HALF = pow(2, -1, P)
random.seed(3)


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


def spin(t):
    z = np.zeros((t + 1, t + 1), dtype=np.int64)
    e, f = z.copy(), z.copy()
    for r in range(t + 1):
        z[r, r] = (t - 2 * r) * HALF % P
        if r:
            e[r - 1, r] = r
        if r < t:
            f[r + 1, r] = t - r
    return z, e, f


class Chain:
    """M(s) for a chain of spins, with lists of the coefficients of 1, s, s^2, ... for the four entries"""

    def __init__(self, ts):
        self.ts = ts
        dims = [t + 1 for t in ts]
        self.dim = d = math.prod(dims)
        one = self.one = np.eye(d, dtype=np.int64)
        site = []
        for i, t in enumerate(ts):
            left, right = np.eye(math.prod(dims[:i]), dtype=np.int64), np.eye(math.prod(dims[i + 1:]), dtype=np.int64)
            site.append([np.kron(np.kron(left, x), right) for x in spin(t)])
        self.Fp, self.Fm = [sum(x[k] for x in site) % P for k in (1, 2)]
        self.words = list(itertools.product(*[range(t, -t - 1, -2) for t in ts]))
        self.weight = {}
        for i, w in enumerate(self.words):
            self.weight.setdefault(sum(w), []).append(i)
        self.v = np.array([math.prod(math.comb(t, (t - m) // 2) for t, m in zip(ts, w)) for w in self.words], dtype=np.int64) % P
        m = [[[one], [0 * one]], [[0 * one], [one]]]
        for z, e, f in site:
            new = []
            for p, q in m:
                n = len(p) + 1
                a, b = [0 * one for _ in range(n)], [0 * one for _ in range(n)]
                for k in range(n - 1):
                    a[k + 1], b[k + 1] = (a[k + 1] + p[k]) % P, (b[k + 1] + q[k]) % P
                    a[k] = (a[k] + mm(p[k], z) + mm(q[k], e)) % P
                    b[k] = (b[k] + mm(p[k], f) - mm(q[k], z)) % P
                new.append([a, b])
            m = new
        (self.A, self.B), (self.C, self.D) = m
        self.CF = [mm(x, self.Fm) for x in self.C]
        self.FB = [mm(self.Fp, x) for x in self.B]

    def on(self, x, m):
        i = self.weight[m]
        return x[np.ix_(i, i)]

    def family(self, h, m, left=False):
        """coefficients of t_h(s), or of the other polynomial L_h(s), on the weight m/2; h is a residue"""
        res = []
        for k in range(5):
            x = 0 * self.one
            if 1 <= k:
                x = x + self.A[k - 1] + self.D[k - 1]
            if k <= 3:
                x = x + h * ((self.D[k] - self.A[k]) % P) - (self.FB if left else self.CF)[k]
            res.append(self.on(x % P, m))
        return res


CACHE = {}


def chain(ts):
    if ts not in CACHE:
        CACHE[ts] = Chain(ts)
    return CACHE[ts]


def expand(roots, top):
    """coefficients of the product of (s - r) for the given residues"""
    c = [1]
    for r in roots:
        c = [((c[i - 1] if i else 0) - r * (c[i] if i < len(c) else 0)) % P for i in range(len(c) + 1)]
    return c + [0] * (top - len(c))


class Conditions:
    """reduction to linear polynomials over commuting matrices X, Y; spins doubled, except that h, j are residues"""

    def __init__(self, spins, h, j, N, X, Y):
        self.N, self.X, self.Y, self.j = N, X, Y, j
        self.one = np.eye(len(X), dtype=np.int64)
        l = [t * HALF % P for t in spins] + [h]
        self.kappa = (j * (j + 1) - sum(x * (x + 1) for x in l)) % P
        self.up, self.lo = expand([-x % P for x in l], 5), expand(l, 5)
        self.rows = [self.image(r) for r in range(N + 1)]

    def image(self, r):
        """the numerical part of the Baxter operator on s^r"""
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
        """p: list of matrices, the coefficients of a polynomial of degree at most N + 1"""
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
        return self.reduce(p)

    def string(self, t, top):
        """the coefficients of u^0, ..., u^top in Delta for the spin t/2"""
        L = t + 1
        z = [expand([(-t + 2 * k) * HALF % P for k in range(L)], L + 1)]   # coefficients of Z(s - u) in powers of u
        for q in range(1, top + 1):
            prev = z[-1]
            z.append([-(i + 1) * (prev[i + 1] if i + 1 <= L else 0) * inv(q) % P for i in range(L + 1)])
        lin = [[self.reduce([x * self.one % P for x in ([0] + c if k else c)]) for c in z] for k in (1, 0)]
        return [sum((mm(lin[0][i][0], lin[1][k - i][1]) - mm(lin[0][i][1], lin[1][k - i][0])) % P for i in range(k + 1)) % P for k in range(top + 1)]

    def listed(self, spins):
        """the conditions of the listed spins at their positions in the two lists of integers and half-odd spins"""
        res = []
        for par in (0, 1):
            for i, t in enumerate(sorted(t for t in spins if t % 2 == par)):
                if t + 1 <= self.N:
                    res.append(self.string(t, i)[i])
        return res


def name(x):
    return str(x // 2) if x % 2 == 0 else f"{x}/2"


def label(ts, d, j):
    return ", ".join(map(name, ts)) + "; " + name(d) + "; " + name(j)


def triples(top, size=10 ** 9):
    return [t for t in itertools.product(range(top + 1), repeat=3) if math.prod(x + 1 for x in t) <= size]


def physical(ch, m, j):
    """a basis of W, the kernel of the power 2J+1 of raising, as columns"""
    i = ch.weight[m]
    x = np.eye(ch.dim, dtype=np.int64)[:, i]
    for _ in range(j + 1):
        x = mm(ch.Fp, x)
    return kernel(x)


def restrict(x, w):
    """the matrix of x on the invariant space spanned by the columns of w"""
    r, piv = rref(w.T)
    b = r[:len(piv)].T
    y = mm(x, b)
    c = y[piv]
    assert (mm(b, c) == y).all()
    return c


def fixed_kernel(mats, n):
    return kernel(np.vstack(mats)) if mats else np.eye(n, dtype=np.int64)


# ------------------------------------------------------------------------------------------------ Theorem 1.1
print("Theorem 1.1: number of solutions after two conditions and after each further one")
X, Y, u = sp.symbols("X Y u")
s = sp.symbols("s")


def exact_conditions(spins, J):
    """the conditions as polynomials with rational coefficients; here the spins are the true ones"""
    N = int(sum(spins) - J)
    up, lo = sp.prod([s + x for x in spins]), sp.prod([s - x for x in spins])
    tau = 2 * s ** 4 + (J * (J + 1) - sum(x * (x + 1) for x in spins)) * s ** 2 + X * s + Y
    op = lambda p: sp.Poly(sp.expand(up * p.subs(s, s - 1) + lo * p.subs(s, s + 1) - tau * p), s)
    im = [op(s ** r) if r else op(sp.Integer(1)) for r in range(N + 1)]

    def reduce(p):
        p = sp.Poly(p, s)
        for k in range(N + 1, 1, -1):
            c = p.coeff_monomial(s ** k)
            p = sp.Poly(sp.expand(p.as_expr() - c / im[k - 2].coeff_monomial(s ** k) * im[k - 2].as_expr()), s)
        return p.coeff_monomial(s), p.coeff_monomial(1)
    res = [list(reduce(im[N].as_expr()))]
    for par in (0, sp.Rational(1, 2)):
        for i, l in enumerate(sorted(x for x in spins if (x - par) % 1 == 0)):
            if 2 * l + 1 <= N:
                Z = sp.expand(sp.prod([s - u - (k - l) for k in range(int(2 * l) + 1)]))
                x, y = reduce(sp.expand(s * Z)), reduce(Z)
                res.append([sp.Poly(sp.expand(x[0] * y[1] - x[1] * y[0]), u).coeff_monomial(u ** i)])
    return res


def solutions(eqs):
    g = sp.groebner([e for e in eqs if e != 0], X, Y, order="grevlex")
    lead = [sp.Poly(e, X, Y).monoms(order="grevlex")[0] for e in g.exprs]
    top = max(max(m) for m in lead) + 1
    return sum(1 for i in range(top + 1) for k in range(top + 1) if not any(i >= m[0] and k >= m[1] for m in lead))


R = sp.Rational
for spins, J in (((1, 1, 1, 1), 1), ((1, 1, 1, 1), 0), ((R(1, 2), 1, 1, R(3, 2)), 1), ((R(1, 2), R(1, 2), 1, 2), 1)):
    spins = tuple(map(sp.Integer, spins)) if all(isinstance(x, int) for x in spins) else tuple(map(sp.nsimplify, spins))
    eqs, out = [], []
    for e in exact_conditions(spins, sp.Integer(J)):
        eqs += e
        out.append(solutions(eqs))
    ts, j = tuple(int(2 * x) for x in spins), 2 * J
    ch = chain(ts)
    dim = len(ch.weight.get(j, [])) - len(ch.weight.get(j + 2, []))
    assert out[-1] == dim
    print("   spins", ", ".join(map(str, spins)), " J =", J, ":", out, " number of states", dim)

# ------------------------------------------------------------------------------------------------ Theorem 1.2
cases = dims = nq = 0
for ts in triples(3, 48):
    ch = chain(ts)
    for d in range(0, 5):
        for j in range((sum(ts) + d) % 2, sum(ts) + d + 1, 2):
            m = d - j
            if m not in ch.weight:
                continue
            w = physical(ch, m, j)
            t = ch.family(d * HALF % P, m)
            n = len(ch.weight[m])
            # the transfer matrix of four spins, on the highest states with the spin J
            if (d + 1) * ch.dim <= 130:
                four = chain(ts + (d,))
                top = kernel(mm(four.Fp, np.eye(four.dim, dtype=np.int64)[:, four.weight[j]])) if j in four.weight else np.zeros((0, 0))
                assert top.shape[1] == w.shape[1]
                if w.shape[1]:
                    full = [restrict(four.on((four.A[k] + four.D[k]) % P, j), top) for k in (1, 0)]
                    here = [restrict(t[k], w) for k in (1, 0)]
                    for e1, e2 in ((1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (2, 1), (0, 3), (4, 0)):
                        tr = []
                        for x, y in (full, here):
                            q = np.eye(len(x), dtype=np.int64)
                            for g in [x] * e1 + [y] * e2:
                                q = mm(q, g)
                            tr.append(int(np.trace(q)) % P)
                        assert tr[0] == tr[1]
                    cases, dims = cases + 1, dims + w.shape[1]
            # the two reflections
            for power, step, target, h in ((j + 1, ch.Fp, d + j + 2, d), (d + 1, ch.Fm, -d - j - 2, -d - 2)):
                x = np.eye(ch.dim, dtype=np.int64)[:, ch.weight[m]]
                for _ in range(power):
                    x = mm(step, x)
                assert n - rank(x) == w.shape[1]
                if target in ch.weight:
                    x = x[ch.weight[target]]
                    assert rank(x) == len(ch.weight[target]) == n - w.shape[1]
                    for p, q in zip(t, ch.family(h * HALF % P, target)):
                        assert (mm(x, p) == mm(q, x)).all()
                    nq += 1
print(f"Theorem 1.2: {cases} spaces compared with the transfer matrix of four spins, {dims} states; {nq} reflections")

cnt = 0
for ts in triples(3, 36):       # the norm, with exact fractions, on the highest states of each spin lowered to weight m
    ch = chain(ts)
    for l in range(sum(ts) % 2, sum(ts) + 1, 2):
        for m in range(-l, l + 1, 2):
            for j in range(0, 7):
                d = m + j
                if d < 0 or l > d + j:
                    continue
                n = (l - m) // 2
                fall = lambda x, r: math.prod([x - i for i in range(r)])
                rise = lambda x, r: math.prod([x + i for i in range(r)])
                lhs = sum(Fraction(fall(n, r) * rise((l + m) // 2 + 1, r), math.factorial(r) * fall(j, r)) for r in range(0, n + 1))
                assert lhs == Fraction(fall((j + d + l) // 2 + 1, n), fall(j, n))
                cnt += 1
print(f"   the norm on one spin in closed form: {cnt} cases")

# ------------------------------------------------------------------------------------------------ Theorem 1.3
n1 = n2 = n3 = n4 = sing = low = 0
smallest = 1.0


def span(mats, v):
    basis, piv, todo = [], [], [v % P]
    while todo:
        x = todo.pop()
        for b, c in zip(basis, piv):
            if x[c]:
                x = (x - int(x[c]) * b) % P
        nz = np.nonzero(x)[0]
        if len(nz) == 0:
            continue
        x = x * inv(x[nz[0]]) % P
        basis.append(x)
        piv.append(nz[0])
        todo += [a @ x % P for a in mats]
    return len(basis)


def polynomial(ch, m):
    """the coefficients P_0 = 1, P_1, ..., P_N of the monic polynomial Pi(h)"""
    S, N = sum(ch.ts), (sum(ch.ts) + m) // 2
    i = ch.weight[m]
    one = np.eye(len(i), dtype=np.int64)
    D = [ch.on(x, m) for x in ch.D]
    U = expand([-t * HALF % P for t in ch.ts], 4)
    c = [one]
    for r in range(1, N + 1):       # compare the coefficients of h^(N+2-r) in D(h) Pi(h) and U(h) Pi(h-1)
        k = N + 2 - r
        x = 0 * one
        for q in range(r):
            e = N - q
            for i2 in range(4):
                if 0 <= k - i2 <= e:
                    if k - i2 == e:
                        x = (x + mm(D[i2], c[q])) % P
                    x = (x - U[i2] * math.comb(e, k - i2) * (-1) ** (e - k + i2) % P * c[q]) % P
        c.append(x * inv(r) % P)
    return c


def value(c, h):
    N, x = len(c) - 1, 0 * c[0]
    for y in c:
        x = (x * h + y) % P
    return x


def falling(x, r):
    y = 1
    for i in range(r):
        y = y * (x - i) % P
    return y


def product_row(ch, m, h):
    row = []
    for i in ch.weight[m]:
        y, shift = 1, 0
        for t, q in zip(ch.ts, ch.words[i]):
            y = y * falling((h + t * HALF + shift) % P, (t + q) // 2) % P
            shift += (t - q) // 2
        row.append(y)
    return np.array(row, dtype=np.int64)


for ts in triples(4, 60):
    ch = chain(ts)
    for m, i in ch.weight.items():
        c = polynomial(ch, m)
        N = len(c) - 1
        for h in (random.randrange(P), random.randrange(P)):
            pi, pm = value(c, h), value(c, h - 1)
            dh = sum(pow(h, k, P) * ch.on(x, m) % P for k, x in enumerate(ch.D)) % P
            assert (mm(dh, pi) == math.prod((h + t * HALF) % P for t in ts) % P * pm % P).all()
            for x, y in zip(ch.family(h, m), ch.family(h, m, True)):
                assert (mm(pi, x) == mm(y, pi)).all()
            assert (np.ones(len(i), dtype=np.int64) @ pi % P == product_row(ch, m, h)).all()
            n1 += 1
            for hh in {h, random.randrange(-6, 7) * HALF % P}:
                e = 2 * (hh - m * HALF) % P
                if any((e + q) % P == 0 for q in range(2, N + 2)):
                    continue
                t = ch.family(hh, m)
                assert span([t[1], t[0]], ch.v[i]) == len(i)
                cond = Conditions(ts, hh, (hh - m * HALF) % P, N, t[1], t[0])
                assert not any(x.any() for x in list(cond.ends()) + cond.listed(ts))
                n2 += 1
        for d in range(0, 7):
            j = d - m
            if j < 0:
                continue
            w = physical(ch, m, j)
            if w.shape[1] == 0:
                continue
            pi = value(c, d * HALF % P)
            bad = any((t - d) % 2 == 0 and t > d and (t + d) // 2 + 1 <= N for t in ts)
            assert (rank(pi) < len(i)) == bad
            sing += bad
            assert rank(mm(pi, w)) == w.shape[1]
            n3 += 1
print(f"Theorem 1.3: the polynomial, both transfers and the product row in {n1} cases; the aligned state and the conditions in {n2}")
print(f"   {n3} spaces of five spins, where the polynomial is injective on the states; it is singular on {sing} larger spaces")

for ts in triples(4, 60):       # the product row on the true joint eigenstates, in floating point
    f = []
    for t in ts:
        jz = np.diag([t / 2 - r for r in range(t + 1)])
        jp = np.zeros((t + 1, t + 1))
        for r in range(1, t + 1):
            jp[r - 1, r] = math.sqrt(r * (t - r + 1))
        f.append((jz, jp, jp.T))
    ch = chain(ts)
    nrm = np.array([math.sqrt(math.prod(math.comb(t, (t - q) // 2) for t, q in zip(ts, w))) for w in ch.words])
    # from the monomial basis to unit vectors: multiply the coordinates by 1/nrm
    eye = [np.eye(t + 1) for t in ts]
    kr = lambda a, b, c: np.kron(np.kron(a, b), c)
    L = [[kr(*[f[i][q] if i == k else eye[i] for i in range(3)]) for q in range(3)] for k in range(3)]
    one = np.eye(ch.dim)
    M = [[[one], [0 * one]], [[0 * one], [one]]]
    for z, e, g in L:
        M = [[[(p[k] @ z + q[k] @ e if k < len(p) else 0) + (p[k - 1] if k else 0) for k in range(len(p) + 1)],
              [(p[k] @ g - q[k] @ z if k < len(p) else 0) + (q[k - 1] if k else 0) for k in range(len(p) + 1)]] for p, q in M]
    (A, B), (C, D) = M
    E, F = sum(x[1] for x in L), sum(x[2] for x in L)
    for m, i in ch.weight.items():
        for d in range(0, 6):
            j = d - m
            if j < 0:
                continue
            p = np.linalg.matrix_power(E, j + 1)[:, i]
            _, sv, vt = np.linalg.svd(p)
            k = int((sv > 1e-7 * max(1, sv.max())).sum())
            w = vt[k:].T
            if w.shape[1] == 0:
                continue
            t = []
            for q in (1, 0):
                x = (A[q - 1] + D[q - 1] if q else 0) + d / 2 * (D[q] - A[q]) - C[q] @ F
                t.append(w.T @ x[np.ix_(i, i)] @ w)
            _, vec = np.linalg.eig(0.6180339 * t[0] + 0.7320508 * t[1])
            row = []
            for q in i:
                y, shift = 1.0, 0
                for a, b in zip(ts, ch.words[q]):
                    y *= math.prod([d / 2 + a / 2 + shift - r for r in range((a + b) // 2)])
                    shift += (a - b) // 2
                row.append(y * nrm[q])
            row = np.array(row)
            val = np.abs(row @ w @ vec) / np.linalg.norm(row)
            smallest = min(smallest, val.min())
            n4 += w.shape[1]
            low += 1
print(f"   the product row on {n4} joint eigenstates in {low} spaces: smallest value for unit vectors {smallest:.4f}")
ch = chain((1, 1, 1))
print("   four spins 1/2, J = 0, words with the last, middle, first spin down:", [int(x) for x in product_row(ch, 1, HALF)])

# ------------------------------------------------------------------------------------------------ Theorem 1.4
tot = extra = long2 = long3 = larger = 0
for ts in [t for t in itertools.combinations_with_replacement(range(7), 3)]:
    ch = chain(ts)
    for d in range(0, 8):
        for m, i in ch.weight.items():
            j, N, n = d - m, (sum(ts) + m) // 2, len(i)
            if j < 0:
                continue
            same = [t for t in ts if (t - d) % 2 == 0]
            if any(t > d and (t + d) // 2 + 1 <= N for t in same):
                continue
            w = physical(ch, m, j)
            t = ch.family(d * HALF % P, m)
            k = sum(1 for x in same if x <= d)
            if d + 1 <= N:
                delta = Conditions(ts, d * HALF % P, j * HALF % P, N, t[1], t[0]).string(d, k)[k]
            else:
                delta = np.zeros((n, n), dtype=np.int64)
            r = [rank(delta)]
            assert n - r[0] == w.shape[1] and not mm(delta, w).any()
            r.append(rank(mm(delta, delta)))
            r.append(rank(mm(mm(delta, delta), delta)))
            tot += 1
            larger += any(x > d for x in same)
            long2 += r[1] < r[0]
            long3 += r[2] < r[1]
            if k % 2:
                assert rank(np.vstack([t[1], delta])) == rank(t[1])
print(f"Theorem 1.4: the last condition cuts out the states in {tot} cases, {larger} of them with a larger spin of the same kind.")
print(f"   It has a block of length two or more in {long2} cases, of length three in {long3} cases")
fam = 0
for ts in itertools.combinations_with_replacement(range(1, 7), 3):
    for d in range(0, 9):
        j = sum(ts) - d - 2
        if j < 0 or j % 2 or any((t - d) % 2 == 0 and t > d for t in ts):
            continue
        ch, m = chain(ts), d - j
        t = ch.family(d * HALF % P, m)
        q = (-(d + 2) * ts[0] * ts[1] * ts[2]) * inv(16) % P
        x, y = t[1], (t[0] - 2 * q * np.eye(len(t[1]), dtype=np.int64)) % P
        w = physical(ch, m, j)
        assert rank(np.vstack([mm(x, w), mm(y, w)])) == w.shape[1] - 1
        g = (x + 12345 * y) % P
        for _ in range(4):
            g = mm(g, g)
        assert len(g) - rank(g) == 2
        fam += 1
print(f"   the level T = 0, Q = -(d+1)abc for J = a+b+c-d-1: {fam} cases, each with a block of length two")

# ------------------------------------------------------------------------------------------------ Theorem 1.5
print("Theorem 1.5: a = 1, d = 0, b(b+1) + c(c+1) = J(J+1)")


def at_zero(ts, d, j, y0=0):
    """at X = 0, Y = y0: dimension of the generalised space, of the joint eigenspace, and of its part in W"""
    ch, m = Chain(ts), d - j
    t = ch.family(d * HALF % P, m)
    n = len(t[1])
    x, y = t[1], (t[0] - y0 * np.eye(n, dtype=np.int64)) % P
    g = (x + 54321 * y) % P
    for _ in range(4):
        g = mm(g, g)
    w = physical(ch, m, j)
    st = np.vstack([x, y])
    return n, w.shape[1], n - rank(g), n - rank(st), w.shape[1] - rank(mm(st, w))


def weight_block(ts, d, j, y0=0):
    """the same for long chains: only the words of weight m are built"""
    m = d - j
    words = {}
    for w in itertools.product(*[range(t, -t - 1, -2) for t in ts]):
        if sum(w) in (m - 4, m - 2, m, m + 2, m + 4):
            words.setdefault(sum(w), []).append(w)
    idx = {k: {w: i for i, w in enumerate(v)} for k, v in words.items()}

    def act(vec, site, kind):
        out = {}
        for w, c in vec.items():
            t, q = ts[site], w[site]
            r = (t - q) // 2
            if kind == "z":
                e, c2 = w, c * (q * HALF % P) % P
            elif kind == "+":
                e, c2 = w[:site] + (q + 2,) + w[site + 1:], c * r % P
            else:
                e, c2 = w[:site] + (q - 2,) + w[site + 1:], c * (t - r) % P
            if c2:
                out[e] = (out.get(e, 0) + c2) % P
        return out

    def add(x, y, f=1):
        for w, c in y.items():
            x[w] = (x.get(w, 0) + f * c) % P
        return x

    def entries(vec):
        """rows (A, B) and (C, D) applied to a vector, as polynomials in s: the factors act from the right"""
        cols = []
        for start in (0, 1):
            col = [[dict(vec)] if start == 0 else [{}], [dict(vec)] if start == 1 else [{}]]
            for site in (2, 1, 0):
                p, q = col
                n = len(p) + 1
                a, b = [{} for _ in range(n)], [{} for _ in range(n)]
                for k in range(n - 1):
                    add(a[k + 1], p[k]); add(b[k + 1], q[k])
                    add(a[k], act(p[k], site, "z")); add(a[k], act(q[k], site, "-"))
                    add(b[k], act(p[k], site, "+")); add(b[k], act(q[k], site, "z"), -1)
                col = [a, b]
            cols.append(col)
        return cols[0][0], cols[1][0], cols[0][1], cols[1][1]
    n = len(words[m])
    X, Y = np.zeros((n, n), dtype=np.int64), np.zeros((n, n), dtype=np.int64)
    dh = d * HALF % P
    for col, w in enumerate(words[m]):
        A, _, _, D = entries({w: 1})
        low = {}
        for site in range(3):
            add(low, act({w: 1}, site, "-"))
        _, _, C, _ = entries(low)
        for mat, k in ((X, 1), (Y, 0)):
            out = {}
            if k:
                add(out, A[k - 1]); add(out, D[k - 1])
            add(out, D[k], dh); add(out, A[k], -dh); add(out, C[k], -1)
            for e, c in out.items():
                if c % P:
                    mat[idx[m][e], col] = c % P
    Y = (Y - y0 * np.eye(n, dtype=np.int64)) % P
    g = (X + 54321 * Y) % P
    for _ in range(4):
        g = mm(g, g)
    return n, None, n - rank(g), n - rank(np.vstack([X, Y])), None


def dimension(ts, d, j):
    """number of states of five spins"""
    lo, hi = max(abs(ts[0] - ts[1]), abs(ts[2] - d) * 0), ts[0] + ts[1]
    return sum(1 for e in range(abs(ts[0] - ts[1]), ts[0] + ts[1] + 1, 2) for f in range(abs(ts[2] - d), ts[2] + d + 1, 2)
               if abs(e - f) <= j <= e + f and (e + f + j) % 2 == 0)


rows = []
for x in range(2, 60):
    for y in range(x, 800):
        z2 = x * x + y * y - 1
        z = math.isqrt(z2)
        if z * z == z2 and (x + y + z) % 2 == 1:
            b, c, j = x - 1, y - 1, z - 1
            N2 = 2 + b + c - j
            if b < 1 or N2 % 2 or N2 < 4:
                continue
            rows.append((N2 // 2, b, c, j))
rows.sort()
done = {}
for N, b, c, j in rows:
    if N > 9 or done.get(N, 0) >= 4:
        continue
    n, _, gen, eig, _ = weight_block((2, b, c), 0, j)
    done[N] = done.get(N, 0) + 1
    print(f"   N = {N}: {label((2, b, c), 0, j)}: space {n}, states {dimension((2, b, c), 0, j)}, at T = Q = 0 dimension {gen}, joint eigenspace {eig}")
    assert (gen, eig) == (5, 2) if N % 2 else eig == 1
print("   all solutions with N = 3:", "; ".join(label((2, b, c), 0, j) for N, b, c, j in rows if N == 3))
for N in (3, 5, 7):
    assert (N, 2 * N - 1, 2 * N * N - 2, 2 * N * N - 1) in rows

cnt = 0
for N, b, c, j in rows:
    if N % 2 == 0 or 3 * (b + 1) * (c + 1) > 420:
        continue
    ch, m = Chain((2, b, c)), -j
    t = ch.family(0, m)
    g = (t[1] + 54321 * t[0]) % P
    for _ in range(4):
        g = mm(g, g)
    k = kernel(g)
    x, y = restrict(t[1], k), restrict(t[0], k)
    assert rank(np.vstack([mm(x, x).ravel()[None], mm(y, y).ravel()[None]])) == 1 and rank(mm(x, y)) == 1
    w = physical(ch, m, j)
    assert rank(np.hstack([w, mm(mm(t[1], t[0]), k)])) == w.shape[1]
    cnt += 1
print(f"   in {cnt} cases X^2 is a multiple of Y^2 at this level, and XY gives the state")

# the two numbers alpha and beta, exactly
cnt = 0
for N, b, c, j in rows:
    if N % 2 == 0 or N > 11 or c > 400:
        continue
    n = N - 1
    bb, cc, J = Fraction(b, 2), Fraction(c, 2), Fraction(j, 2)
    lam = [(bb + cc - k) * (bb + cc - k + 1) - J * (J + 1) for k in range(n + 1)]
    gam = lambda k: Fraction(k * (b - k + 1) * (c - k + 1) * (b + c - k + 2), 4 * (b + c - 2 * k + 1) * (b + c - 2 * k + 3))
    pol = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    for k in range(1, n):
        q = [Fraction(0)] + pol[k]
        for i, x in enumerate(pol[k - 1]):
            q[i] -= gam(k) * x
        pol.append(q)
    ev = lambda p, x: sum(c0 * x ** i for i, c0 in enumerate(p))

    def op(p):          # the operator of two spins, on a list of coefficients
        out = [Fraction(0)] * (len(p) + 2)
        for r, c0 in enumerate(p):
            for k in range(r + 1):
                e = math.comb(r, k)
                for i, q in enumerate((bb * cc, bb + cc, Fraction(1))):
                    out[i + k] += c0 * e * q * ((-1) ** (r - k) + (-1) ** i)
            out[r + 2] -= 2 * c0
        while len(out) > 1 and out[-1] == 0:
            out.pop()
        return out
    for k in range(n + 1):
        want = [lam[k] * x for x in pol[k]]
        got = op(pol[k])
        assert got + [0] * (len(want) - len(got)) == want
    q = pol[n]
    assert ev(q, 1) == 0 and lam[n] == 0
    hh = [Fraction(0)] * (n - 1)          # q = (s^2 - 1) hh
    for i in range(n, 1, -1):
        hh[i - 2] = q[i] + (hh[i] if i < n - 1 else 0)
    norm = [Fraction(1)]
    for k in range(1, n):
        norm.append(norm[-1] * gam(k))

    def solve(p):       # the inverse on polynomials of degree below n, evaluated at 1
        p = list(p)
        val = Fraction(0)
        for k in range(len(p) - 1, -1, -1):
            x = p[k]
            for i, y in enumerate(pol[k]):
                p[i] -= x * y
            val += x / lam[k] * ev(pol[k], 1)
        return val
    alpha, beta = solve([Fraction(0)] + hh), solve(hh)
    c0 = norm[n - 1] / ev(pol[n - 1], 1)
    assert alpha == c0 * sum(ev(pol[k], 1) ** 2 / (norm[k] * lam[k]) for k in range(1, n, 2))
    assert beta == c0 * sum(ev(pol[k], 1) ** 2 / (norm[k] * lam[k]) for k in range(0, n, 2)) == -q[0] / (2 * bb * cc)
    assert alpha * beta > 0
    cnt += 1
print(f"   alpha and beta computed exactly in {cnt} cases, always with the same sign")

# ------------------------------------------------------------------------------------------------ all exceptions
tot = bigger = 0
found = []
for ts in itertools.combinations_with_replacement(range(0, 9), 3):
    ch = Chain(ts)
    for d in range(0, 9):
        for m, i in ch.weight.items():
            j, N, n = d - m, (sum(ts) + m) // 2, len(i)
            if j < 0:
                continue
            w = dimension(ts, d, j)
            if w == 0:
                continue
            tot += 1
            if all((t - d) % 2 or t <= d or (t + d) // 2 + 1 > N for t in ts):
                continue                                   # covered by Theorem 1.4
            bigger += 1
            t = ch.family(d * HALF % P, m)
            k = n - rank(np.vstack(Conditions(ts, d * HALF % P, j * HALF % P, N, t[1], t[0]).listed(ts + (d,))))
            assert k >= w
            if k > w:
                found.append((label(ts, d, j), n, w, k))
print(f"All conditions together, spins up to 4: {tot} cases, {bigger} of them outside Theorem 1.4. Too large in {len(found)} cases:")
for x in found:
    print("   ", *x)

# ------------------------------------------------------------------------------------------------ exact fractions
print("Exact fractions: dimension of the generalised space and of the joint eigenspace")


def exact(ts, d, j, y0):
    sites = []
    dims = [t + 1 for t in ts]
    for i, t in enumerate(ts):
        z = sp.diag(*[sp.Rational(t - 2 * r, 2) for r in range(t + 1)])
        e, f = sp.zeros(t + 1), sp.zeros(t + 1)
        for r in range(t + 1):
            if r:
                e[r - 1, r] = r
            if r < t:
                f[r + 1, r] = t - r
        sites.append((z, e, f))
    words = [w for w in itertools.product(*[range(d0) for d0 in dims]) if sum(t - 2 * r for t, r in zip(ts, w)) == d - j]
    near = [w for w in itertools.product(*[range(d0) for d0 in dims]) if sum(t - 2 * r for t, r in zip(ts, w)) == d - j - 2]

    def entry(kind, out, inp):
        """matrix entry of A, B, C or D between two words, as a polynomial in s"""
        r, c = kind
        row = [[sp.Integer(1) if q == r else sp.Integer(0)] for q in range(2)]
        for (z, e, f), o, i in zip(sites, out, inp):
            L = (([z[o, i], int(o == i)], [f[o, i], 0]), ([e[o, i], 0], [-z[o, i], int(o == i)]))
            new = []
            for q in range(2):
                acc = [sp.Integer(0)] * (len(row[0]) + 1)
                for p in range(2):
                    for k1, x in enumerate(row[p]):
                        if x:
                            acc[k1] += x * L[p][q][0]
                            acc[k1 + 1] += x * L[p][q][1]
                new.append(acc)
            row = new
        return row[c]
    n, h = len(words), sp.Rational(d, 2)
    Xm, Ym = sp.zeros(n), sp.zeros(n)
    low = sp.zeros(len(near), n)
    for a, o in enumerate(near):
        for b, i in enumerate(words):
            diff = [k for k in range(3) if o[k] != i[k]]
            if len(diff) == 1 and o[diff[0]] == i[diff[0]] + 1:
                low[a, b] = ts[diff[0]] - i[diff[0]]
    for a, o in enumerate(words):
        cr = [entry((1, 0), o, i) for i in near]
        for b, i in enumerate(words):
            A, D = entry((0, 0), o, i), entry((1, 1), o, i)
            Xm[a, b] = A[0] + D[0] + h * (D[1] - A[1]) - sum(cr[k][1] * low[k, b] for k in range(len(near)))
            Ym[a, b] = h * (D[0] - A[0]) - sum(cr[k][0] * low[k, b] for k in range(len(near)))
    Ym = Ym - y0 * sp.eye(n)
    g = Xm + 7 * Ym
    return n, n - (g ** 6).rank(), n - Xm.col_join(Ym).rank()


for ts, d, j, y0 in (((2, 5, 16), 0, 17, 0), ((2, 6, 10), 0, 12, 0), ((2, 7, 8), 0, 11, 0), ((4, 6, 6), 2, 4, 72)):
    print("   ", label(ts, d, j), " T = 0, 2Q =", y0, ":", exact(ts, d, j, y0))
