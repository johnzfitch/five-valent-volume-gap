"""Numbers for the paper "What One Direction Remembers".

All operators are built from spin matrices, in the basis of monomials x^(2j-r) y^r, with the entries taken modulo
the prime 268435399. A wrong identity between matrices with small rational entries would pass such a test only by a
rare accident. Spins are doubled in the code. Needs numpy. Run: python direction.py > direction.txt
"""
import itertools, math, random
from collections import Counter
import numpy as np

P = 268435399
HALF = pow(2, -1, P)
random.seed(1)


def mm(a, b):
    return (a @ b) % P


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
        a[r] = a[r] * pow(int(a[r, c]), -1, P) % P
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
    """J_z, J_+, J_- for the spin t/2"""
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
    """the matrix M(s) for a chain of spins; A, B, C, D are lists of coefficients of 1, s, s^2, ..."""

    def __init__(self, ts):
        self.ts = ts
        dims = [t + 1 for t in ts]
        self.dim = d = math.prod(dims)
        one = self.one = np.eye(d, dtype=np.int64)
        self.site = []
        for i, t in enumerate(ts):
            left, right = np.eye(math.prod(dims[:i]), dtype=np.int64), np.eye(math.prod(dims[i + 1:]), dtype=np.int64)
            self.site.append([np.kron(np.kron(left, x), right) for x in spin(t)])
        self.Fz, self.Fp, self.Fm = [sum(s[k] for s in self.site) % P for k in range(3)]
        self.words = list(itertools.product(*[range(t, -t - 1, -2) for t in ts]))
        self.weight = {}
        for i, w in enumerate(self.words):
            self.weight.setdefault(sum(w), []).append(i)
        self.v = np.array([math.prod(math.comb(t, (t - m) // 2) for t, m in zip(ts, w)) for w in self.words], dtype=np.int64) % P
        m = [[[one], [0 * one]], [[0 * one], [one]]]
        for z, e, f in self.site:
            new = []
            for p, q in m:
                n = len(p) + 1
                a = [0 * one for _ in range(n)]
                b = [0 * one for _ in range(n)]
                for k in range(n - 1):
                    a[k + 1] = (a[k + 1] + p[k]) % P
                    b[k + 1] = (b[k + 1] + q[k]) % P
                    a[k] = (a[k] + mm(p[k], z) + mm(q[k], e)) % P
                    b[k] = (b[k] + mm(p[k], f) - mm(q[k], z)) % P
                new.append([a, b])
            m = new
        (self.A, self.B), (self.C, self.D) = m

    def on(self, x, m):
        i = self.weight[m]
        return x[np.ix_(i, i)]


def span(mats, v):
    """dimension of the space generated from the column v by commuting matrices"""
    basis, piv, todo = [], [], [v % P]
    while todo:
        x = todo.pop()
        for b, c in zip(basis, piv):
            if x[c]:
                x = (x - int(x[c]) * b) % P
        nz = np.nonzero(x)[0]
        if len(nz) == 0:
            continue
        x = x * pow(int(x[nz[0]]), -1, P) % P
        basis.append(x)
        piv.append(nz[0])
        todo += [a @ x % P for a in mats]
    return len(basis)


def at(poly, s):
    return sum(pow(s % P, k, P) * x % P for k, x in enumerate(poly)) % P


def pmul(a, b):
    r = [0 * a[0] for _ in range(len(a) + len(b) - 1)]
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] = (r[i + j] + mm(x, y)) % P
    return r


def triples(top, size):
    return [t for t in itertools.product(range(top + 1), repeat=3) if math.prod(x + 1 for x in t) <= size]


# ---------------------------------------------------------------- Theorem 1.1
chains = triples(4, 100) + [(1, 1, 1, 1), (2, 1, 2, 1), (1, 3, 1, 2), (1, 1, 1, 1, 1), (2, 2, 1, 1), (2, 2, 2, 2), (3, 0, 1, 3), (1,) * 6]
count = dim = 0
for ts in chains:
    ch = Chain(ts)
    for m, i in ch.weight.items():
        assert span([ch.on(x, m) for x in ch.D[:-1]], ch.v[i]) == len(i)
        count, dim = count + 1, dim + len(i)
print(f"Theorem 1.1: the aligned state generates every weight space. {len(chains)} chains, {count} weight spaces, dimension {dim}")

# ---------------------------------------------------------------- Theorems 1.2 and 1.3
table, wrong = {}, 0
for ts in triples(4, 100):
    ch = Chain(ts)
    for m, i in ch.weight.items():
        d1, d0, one = ch.on(ch.D[1], m), ch.on(ch.D[0], m), np.eye(len(i), dtype=np.int64)
        for w, k in Counter(tuple(sorted(ch.words[q])) for q in i).items():
            x, y, z = [q * HALF % P for q in w]
            a = (d1 - (x * y + x * z + y * z) % P * one) % P
            b = (d0 + x * y % P * z % P * one) % P
            g = (a + 777 * b) % P
            g2 = mm(g, g)
            low = rref(kernel(mm(mm(g2, g2), g2)).T)[0].T
            assert low.shape[1] == k
            # the dimension in Theorem 1.2
            pred = 1
            for par in (0, 1):
                left = 0
                for lab in sorted({q for q in w if q % 2 == par}, key=lambda q: -abs(q)):
                    sites = sum(1 for t in ts if t % 2 == par and t >= abs(lab))
                    r = w.count(lab)
                    pred *= math.comb(sites - left, r)
                    left += r
            wrong += pred != k
            pv = [int(np.nonzero(low[:, q])[0][0]) for q in range(k)]
            l = mm(a, low)[pv]
            rk, z = [k], np.eye(k, dtype=np.int64)
            for _ in range(5):
                z = mm(z, l)
                rk.append(rank(z))
            rk.append(0)
            blocks = tuple(sorted((q for q in range(1, 6) for _ in range(rk[q - 1] - 2 * rk[q] + rk[q + 1])), reverse=True))
            table.setdefault(k, Counter())[blocks] += 1
assert wrong == 0
print("Theorems 1.2 and 1.3: number of words -> block sizes of the coefficient D_1, with the number of cases")
for k in sorted(table):
    print("  ", k, "->", ", ".join(f"{b}: {n}" for b, n in table[k].items()))

# ---------------------------------------------------------------- Theorem 1.4
sh = si = 0
for ts in [(1, 1), (2, 1), (2, 2), (1, 1, 1), (2, 1, 2), (2, 2, 2), (3, 1, 2), (1, 0, 3), (4, 2, 2), (1, 1, 1, 1), (2, 1, 1, 1), (2, 2, 1, 2)]:
    ch = Chain(ts)
    n, D, one = len(ts), ch.D, ch.one
    up, lo = [one], [one]
    for t in ts:
        up, lo = pmul(up, [t * HALF % P * one, one]), pmul(lo, [-t * HALF % P * one, one])
    for trial in range(4):
        args = [random.randrange(P) for _ in range(trial)]
        for sign, top, op in ((1, up, ch.Fp), (-1, lo, ch.Fm)):
            poly, val = top, ch.v
            for s in args:
                ds = at(D, s)
                val = ds @ val % P
                f = [sign * sum(pow(s, k - 1 - j, P) * D[k] % P for k in range(j + 1, n + 1)) % P for j in range(n)]
                f[0] = (f[0] + ds) % P
                poly = pmul(poly, f)
            r = [x.copy() for x in poly]
            while len(r) > n:
                q = r.pop()
                for j in range(n):
                    r[len(r) - n + j] = (r[len(r) - n + j] - mm(q, D[j])) % P
            assert (op @ val % P == sign * r[n - 1] @ ch.v % P).all()
            sh += 1
    block = lambda s: np.block([[at(x, s) for x in row] for row in ((ch.A, ch.B), (ch.C, ch.D))])
    j = ts[0] * HALF % P
    z, e, f = ch.site[0]
    t1 = np.block([[z, f], [e, -z % P]])
    im = []
    for s in (j + 1, -j):
        r, piv = rref(block(s).T)
        im.append(r[:len(piv)].T)
    assert rank(np.hstack(im)) == 2 * ch.dim == im[0].shape[1] + im[1].shape[1]
    assert not ((mm(t1, im[0]) - j * im[0]) % P).any() and not ((mm(t1, im[1]) + (j + 1) * im[1]) % P).any()
    si += 1
print(f"Theorem 1.4: {sh} shifts by division with remainder, {si} sites from two images")


# ---------------------------------------------------------------- Theorem 1.5
def poch(x, n):
    r = np.eye(len(x), dtype=np.int64)
    for i in range(n):
        r = mm(r, (x + i * np.eye(len(x), dtype=np.int64)) % P)
    return r


def power(x, n):
    r = np.eye(len(x), dtype=np.int64)
    for _ in range(n):
        r = mm(r, x)
    return r


def moments(ts, u, w, top):
    """R_0, R_1, ... from the recurrence, for the sites a, c, b with the shifts 0, -u, w-u"""
    ch = Chain(ts)
    za, ea, fa = ch.site[0]
    zc, ec, fc = ch.site[1]
    zb, eb, fb = ch.site[2]
    one = ch.one
    m = [[[one], [0 * one]], [[0 * one], [one]]]
    for (z, e, f), x in zip(ch.site, (0, u, u - w)):
        new = []
        for p, q in m:
            n = len(p) + 1
            a = [0 * one for _ in range(n)]
            b = [0 * one for _ in range(n)]
            for k in range(n - 1):
                a[k + 1], b[k + 1] = (a[k + 1] + p[k]) % P, (b[k + 1] + q[k]) % P
                a[k] = (a[k] + mm(p[k], (z + x * one) % P) + mm(q[k], e)) % P
                b[k] = (b[k] + mm(p[k], f) + mm(q[k], (x * one - z) % P)) % P
            new.append([a, b])
        m = new
    D = m[1][1]
    mu = (np.diag(ch.Fz) + w) % P
    c = ts[1] * HALF % P

    def value(s):
        r = 0 * one
        for x in reversed(D):
            r = (r * s[None, :] + x) % P
        return r
    R = [0 * one, one]
    for n in range(top):
        s = (mu + n) % P
        a = np.diag(((s + u) * (s + u + 1) - c * (c + 1)) % P)
        R.append((mm((value((s + 1) % P) - value(s) - a) % P, R[-1]) - n * mm(value(s), R[-2])) % P)
    return ch, R[1:], ((za + zc + u * one) % P, (ea + ec) % P, (fa + fc) % P), ((zc + zb + w * one) % P, (ec + eb) % P, (fc + fb) % P)


n1 = n2 = n3 = 0
for ts in triples(3, 36):
    for u, w in ((0, 0), (pow(5, -1, P), -3 * pow(7, -1, P) % P)):
        ch, R, X, Y = moments(ts, u, w, 6)
        for k in range(1, 7):
            s = 0 * ch.one
            for h in range(k + 1):
                one = ch.one
                s = (s + math.comb(k, h) * mm(mm(poch((Y[0] + (h + 1) * one) % P, k - h), mm(power(Y[2], h), power(X[1], h))), poch((X[0] + (h + 1) * one) % P, k - h))) % P
            assert (s == R[k]).all()
            n1 += 1
            for l in range(1, k):
                assert (mm(R[k], R[l]) == mm(R[l], R[k])).all()
                n2 += 1
        # directly with k spinors: all of them up before and after
        if ch.dim <= 18:
            for k in (1, 2, 3):
                d = ch.dim
                state = {(0,) * k: ch.one.copy()}      # spinor pattern -> operator on the three sites
                for i in range(k, 0, -1):              # L_k acts first
                    new = {}
                    for pat, op in state.items():
                        z, e, f = X
                        up = pat[i - 1] == 0
                        diag = (i * ch.one + (z if up else 2 * u * ch.one - z)) % P
                        new[pat] = (new.get(pat, 0) + mm(diag, op)) % P
                        q = pat[:i - 1] + (1 - pat[i - 1],) + pat[i:]
                        new[q] = (new.get(q, 0) + mm(e if up else f, op)) % P
                    state = new
                for i in range(1, k + 1):              # then the other string, in the opposite order
                    new = {}
                    for pat, op in state.items():
                        z, e, f = Y
                        up = pat[i - 1] == 0
                        diag = (i * ch.one + (z if up else 2 * w * ch.one - z)) % P
                        new[pat] = (new.get(pat, 0) + mm(diag, op)) % P
                        q = pat[:i - 1] + (1 - pat[i - 1],) + pat[i:]
                        new[q] = (new.get(q, 0) + mm(e if up else f, op)) % P
                    state = new
                assert (state[(0,) * k] == R[k]).all()
                n3 += 1
print(f"Theorem 1.5: recurrence against the ordered sum in {n1} cases, {n2} commutators, {n3} products of spinor strings")


# ---------------------------------------------------------------- Theorem 1.6
def frac(x, den=64):
    """a fraction with a small power of two below"""
    for q in (1, 2, 4, 8, 16, 32, 64):
        y = x * q % P
        y = y - P if y > P // 2 else y
        if abs(y) < 10 ** 6:
            return f"{y}/{q}" if q > 1 else str(y)
    return "?"


ch, R, _, _ = moments((2, 1, 9), 0, 0, 4)
print("Theorem 1.6, spins 1, 1/2, 9/2: two words with the same first three numbers")
for w in ((-2, -1, 7), (0, -1, -9)):
    i = ch.words.index(w)
    print("   labels", ", ".join(f"{x / 2:g}" for x in w), " R_1..R_4 =", ", ".join(frac(int(R[k][i, i])) for k in range(1, 5)))
for c2 in (1, 2, 3, 4):
    ts = (c2 + 2, c2, c2 + 2)
    ch, R, _, _ = moments(ts, 0, 0, 2 * c2 + 5)
    gens = R[1:]
    g = sum(random.randrange(P) * x % P for x in gens) % P
    for _ in range(4):
        g = mm(g, g)
    low = rref(kernel(g).T)[0].T
    k = low.shape[1]
    pv = [int(np.nonzero(low[:, i])[0][0]) for i in range(k)]
    a = [mm(x, low)[pv] for x in gens]
    sq = rref(np.array([mm(x, y).ravel() for x in a for y in a]))
    b = sq[0][:len(sq[1])]
    while True:
        r = rref(np.vstack([b] + [mm(q.reshape(k, k), x).ravel()[None, :] for q in b for x in a]))
        if len(r[1]) == len(b):
            break
        b = r[0][:len(r[1])]
    full = [rank(np.vstack([b] + [x.ravel()[None, :] for x in a[:q]])) - len(b) for q in range(1, len(a) + 1)]
    print(f"   spins {c2 / 2 + 1:g}, {c2 / 2:g}, {c2 / 2 + 1:g}: directions needed where all R_k vanish: {full[-1]}, reached with R_1..R_{full.index(full[-1]) + 1}")
