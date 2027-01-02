"""Examples and tests for the paper "Every Extra State".

python -I -B every.py > every.txt                       all tests, about thirteen minutes
python -I -B every.py 13 15 17 31/2 3/2                 all extra states if the first spin is left out; the common spin is last

No proof uses this program. All numbers are exact. Needs SymPy and python-flint.
"""
import random
import sys
from fractions import Fraction as Fr
from itertools import combinations_with_replacement, product
from math import isqrt

import sympy as sp
from flint import fmpq, fmpq_mat, fmpq_poly, fmpz_poly

HALF = Fr(1, 2)


def q(x):
    x = Fr(x)
    return fmpq(x.numerator, x.denominator)


def cas(l):
    return l * (l + 1)


# ------------------------------------------------------------------------------------------- the test of Theorem 1.3
def interval(spins, J, lo, hi, first=False):
    """determinant of the matrix of D on lo, ..., hi as a polynomial in Y at X = 0, and its derivative with respect to X.
    The diagonal is tau(j) = 2j^4 + kappa j^2 + Xj + Y, so the sign differs from the text by (-1)^size"""
    kappa = cas(J) - sum(cas(l) for l in spins)
    one, zero = fmpq_poly([1]), fmpq_poly([0])
    d0, d1, e0, e1 = zero, one, zero, zero
    j = lo
    while j <= hi:
        t = fmpq_poly([q(2 * j ** 4 + kappa * j * j), 1])
        link = Fr(1)
        for l in spins:
            link *= (j + l) * (j - 1 - l)
        link = q(link) if j > lo else q(0)
        d0, d1, e0, e1 = d1, t * d1 - link * d0, e1, t * e1 + q(j) * d1 - link * e0
        j += 1
    return (d1, e1) if first else d1


def order(d, others):
    """the spins a < c of the kind of d and the remaining spin b, or None"""
    kind = sorted(l for l in others if (l - d).denominator == 1 and l >= d)
    if min(others) <= d or len(kind) < 2 or kind[0] == kind[1]:
        return None
    rest = list(others)
    rest.remove(kind[0])
    rest.remove(kind[1])
    b = rest[0]
    if (b - d).denominator == 1 and b < kind[1]:
        return None
    return kind[0], b, kind[1]


def extra(d, others, J):
    """the monic polynomial in Y whose zeros are the extra states if d is left out, or None"""
    o = order(d, others)
    if o is None:
        return None
    a, b, c = o
    h = c - a
    if not max(b - d - h + 1, h + d - b) <= J <= b + d + h - 1:
        return None
    g = interval((a, b, c, d), J, d + 1, a).gcd(interval((a, b, c, d), J, a + 1, c))
    return g if g.degree() > 0 else None


def means(d, others, J, Y):
    """the two quotients of derivatives, the number k, and the test for the dimension five"""
    a, b, c = order(d, others)
    out = []
    for lo, hi in ((d + 1, a), (a + 1, c)):
        m, mx = interval((a, b, c, d), J, lo, hi, True)
        out.append((Fr(str(mx(q(Y)))), Fr(str(m.derivative()(q(Y))))))
    (mx, my), (px, py) = out
    assert mx * px != 0
    return mx / my, px / py, mx * px / (my * py), my * py * (mx * py + my * px) != 0


def name(*spins):
    return ", ".join(str(s) for s in spins)


def describe(d, others, J):
    g = extra(d, others, J)
    if g is None:
        return "no extra state"
    out = []
    for f, e in g.factor()[1]:
        assert e == 1
        if f.degree() == 1:
            Y = -Fr(str(f[0])) / Fr(str(f[1]))
            x, y, k, five = means(d, others, J, Y)
            out.append(f"T = 0, Q = {Y / 2}, means {x} and {y}, k = {k}, dimension five: {five}")
        else:
            out.append(f"T = 0, 2Q a zero of {f}")
    return "; ".join(out)


# ------------------------------------------------------------------------------------------- matrices
def space(l3, h, m):
    """X and Y of t_h(s) on the states of three spins with the weight m, in the basis J_-^i of the top states"""
    words = [w for w in product(*[range(int(2 * l) + 1) for l in l3]) if sum(l - i for l, i in zip(l3, w)) == m]
    index = {w: i for i, w in enumerate(words)}
    n = len(words)
    if n == 0:
        return None

    def apply(op, site, vec):
        out = {}
        for w, x in vec.items():
            l, i = l3[site], w[site]
            if op == "z":
                y, v = l - i, w
            elif op == "-":
                if i == 2 * l:
                    continue
                y, v = Fr(1), w[:site] + (i + 1,) + w[site + 1:]
            else:
                if i == 0:
                    continue
                y, v = Fr(i * (2 * l - i + 1)), w[:site] + (i - 1,) + w[site + 1:]
            out[v] = out.get(v, 0) + x * y
        return out

    def plus(u, v, f=1):
        out = dict(u)
        for w, x in v.items():
            out[w] = out.get(w, 0) + f * x
        return out
    entry = {(0, 0): ("z", 1), (0, 1): ("-", 1), (1, 0): ("+", 1), (1, 1): ("z", -1)}

    def chain(r, c, vec):
        """coefficients of s^0, ..., s^3 of the entry (r, c) of the product of the three factors, applied to vec"""
        cur = {(c, 0): vec}
        for site in (2, 1, 0):
            new = {}
            for (k, p), v in cur.items():
                for i in (0, 1):
                    op, f = entry[i, k]
                    new[i, p] = plus(new.get((i, p), {}), apply(op, site, v), f)
                new[k, p + 1] = plus(new.get((k, p + 1), {}), v)
            cur = new
        return [cur.get((r, p), {}) for p in range(4)]
    X, Y = [[0] * n for _ in range(n)], [[0] * n for _ in range(n)]
    for w, j in index.items():
        v = {w: Fr(1)}
        A, D = chain(0, 0, v), chain(1, 1, v)
        low = {}
        for site in range(3):
            low = plus(low, apply("-", site, v))
        C = chain(1, 0, low)
        x = plus(plus(plus(plus(A[0], A[1], -h), D[0]), D[1], h), C[1], -1)
        y = plus(plus(plus({}, A[0], -h), D[0], h), C[0], -1)
        for M, vec in ((X, x), (Y, y)):
            for u, z in vec.items():
                if z:
                    M[index[u]][j] = z
    return tuple(fmpq_mat(n, n, [q(x) for row in M for x in row]) for M in (X, Y))


def real_and_simple(M):
    p = M.charpoly()
    p = fmpz_poly([int(x) for x in (p * p.denom()).coeffs()])
    roots = p.complex_roots()
    return all(z.imag == 0 for z, _ in roots), all(e == 1 for _, e in roots)


def reflected():
    print("Theorem 1.2: the reflected space")
    labels = [Fr(k, 2) for k in range(7)]
    count = largest = 0
    for l3 in combinations_with_replacement(labels, 3):
        for d in labels:
            S = sum(l3) + d
            if min(l3) > d + HALF:
                continue
            J = S - int(S)
            while J <= S:
                XY = space(l3, -d - 1, -d - 1 - J)
                J += 1
                if XY is None or XY[0].nrows() > 14:
                    continue
                X, Y = XY
                assert X * Y == Y * X
                assert real_and_simple(X)[0] and real_and_simple(Y)[0]
                assert any(real_and_simple(X + fmpq(c, 7) * Y)[1] for c in range(1, 9))
                count += 1
                largest = max(largest, X.nrows())
    print(f"   {count} spaces up to the dimension {largest} with another spin at most d + 1/2: X and Y commute, and their joint spectrum is real and simple")
    X, Y = space((Fr(3, 2), Fr(5, 2), Fr(7, 2)), Fr(-3, 2), Fr(-9, 2))
    print("   d = 1/2, other spins 3/2, 5/2, 7/2, J = 3: characteristic polynomial of X", X.charpoly(), " ranks of X, X^2, X^3:", X.rank(), (X * X).rank(), (X * X * X).rank())
    X, Y = space((Fr(3, 2),) * 3, Fr(-1), Fr(-5, 2))
    print("   d = 0, other spins 3/2, 3/2, 3/2, J = 3/2: characteristic polynomial of X", X.charpoly(), " real:", real_and_simple(X)[0])


# ------------------------------------------------------------------------------------------- Lemma 3.1
def conditions():
    """the length conditions against the displaced determinants, with Groebner bases"""
    print("Lemma 3.1: the length conditions are determinants")
    X, Y, s, u = sp.symbols("X Y s u")
    random.seed(7)
    done = equal = 0
    sizes = []
    while done < 24:
        nums = [Fr(random.randint(0, 4), 2) for _ in range(4)]
        if random.random() < .6:
            nums[1] = nums[0]                       # equal spins
        if random.random() < .5:
            nums[2] = nums[0] + 1                   # a second place in the same list
        N = random.randint(2, 4)
        J = sum(nums) - N
        if J < 0 or not any(2 * l + 1 <= N for l in nums):
            continue
        marks = sorted(l for l in nums if random.random() < .85)
        nums = [sp.Rational(x.numerator, x.denominator) for x in nums]
        JJ = sum(nums) - N
        kappa = JJ * (JJ + 1) - sum(l * (l + 1) for l in nums)
        tau = 2 * s ** 4 + kappa * s ** 2 + X * s + Y
        plus = sp.prod([s + l for l in nums])
        minus = sp.prod([s - l for l in nums])
        D = lambda p: sp.expand(plus * p.subs(s, s - 1) + minus * p.subs(s, s + 1) - tau * p)
        images = [sp.Poly(D(s ** r), s) for r in range(N + 1)]

        def red(p):
            p = sp.Poly(sp.expand(p), s)
            for r in range(N - 1, -1, -1):
                c = images[r].coeff_monomial(s ** (r + 2))
                p = p - images[r] * sp.Poly(p.coeff_monomial(s ** (r + 2)) / c, s)
            return sp.expand(p.coeff_monomial(s)), sp.expand(p.coeff_monomial(1))
        ends = [x for x in red(images[N].as_expr()) if x != 0]
        first, second = list(ends), list(ends)
        for kind in (0, 1):
            row = [l for l in marks if int(2 * l) % 2 == kind]
            for i, l in enumerate(row):
                if 2 * l + 1 > N:
                    continue
                l_ = sp.Rational(l.numerator, l.denominator)
                Z = sp.prod([s - u + l_ - k for k in range(int(2 * l) + 1)])
                a, b = red(s * Z), red(Z)
                first.append(sp.Poly(sp.expand(a[0] * b[1] - a[1] * b[0]), u).coeff_monomial(u ** i))
                n = int(2 * l) + 1
                M = sp.zeros(n, n)
                for k in range(n):
                    j = u - l_ + k
                    M[k, k] = -tau.subs(s, j)
                    if k:
                        M[k, k - 1] = plus.subs(s, j)
                    if k < n - 1:
                        M[k, k + 1] = minus.subs(s, j)
                second.append(sp.Poly(sp.expand(M.det(method="berkowitz")), u).coeff_monomial(u ** i))
        whole = lambda x: sp.Poly(x, X, Y, domain="QQ").clear_denoms(convert=True)[1].as_expr()
        G = [sp.groebner([whole(x) for x in L if x != 0], X, Y, order="grevlex", modulus=32003) for L in (first, second)]
        assert set(G[0].exprs) == set(G[1].exprs)
        done += 1
        equal += len(set(marks)) < len(marks)
        sizes.append(len(first) - len(ends))
    print(f"   {done} ideals, {equal} of them with equal marked spins, up to {max(sizes)} length conditions: both lists generate the same ideal (modulo 32003)")


# ------------------------------------------------------------------------------------------- Theorems 1.3 and 1.4
KNOWN = {"3/2, 5/2, 7/2; 1/2; 3", "1, 3, 5; 0; 6", "1, 7/2, 4; 0; 11/2", "3/2, 9/2, 11/2; 1/2; 5", "2, 3, 3; 1; 2", "2, 4, 6; 1; 4", "2, 5, 11/2; 1; 15/2",
         "3, 7/2, 4; 2; 3/2", "3, 4, 6; 2; 5", "7/2, 9/2, 11/2; 5/2; 4", "4, 5, 11/2; 3; 7/2", "5, 6, 6; 2; 4", "5, 6, 6; 4; 3"}


def search():
    print("Theorem 1.3: all outer spins up to 13/2")
    labels = [Fr(k, 2) for k in range(14)]
    cases, found = 0, {}
    for o in combinations_with_replacement(labels, 3):
        for d in labels:
            S = sum(o) + d
            J = S - int(S)
            while J <= S:
                cases += 1
                g = extra(d, o, J)
                if g is not None:
                    found[f"{name(*o)}; {d}; {J}"] = describe(d, o, J)
                J += 1
    print(f"   {cases} cases, {len(found)} with an extra state, the same as in the direct search of the earlier paper: {set(found) == KNOWN}")
    for key, text in found.items():
        print("   ", key, " ", text)
    count, five, signs, kmin = 0, 0, 0, None
    both = 0
    labels = [Fr(k, 2) for k in range(1, 2 * 24 + 1)]
    for d in [Fr(0)] + labels:
        for g in range(1, int(24 - d)):
            for h in range(1, int(24 - d) - g + 1):
                a, c = d + g, d + g + h
                for b in labels:
                    if b <= d or ((b - d).denominator == 1 and b < c):
                        continue
                    J = max(b - d - h + 1, h + d - b)
                    while J <= b + d + h - 1:
                        if J >= 0 and extra(d, (a, b, c), J) is not None:
                            for f, _ in extra(d, (a, b, c), J).factor()[1]:
                                count += 1
                                if f.degree() == 1:
                                    x, y, k, test = means(d, (a, b, c), J, -Fr(str(f[0])) / Fr(str(f[1])))
                                    five += test
                                    signs += x > 0 and y > 0
                                    both += g > 1 and h > 1
                        J += 1
    print(f"   outer spins up to 24: {count} extra states, {five} with the dimension five, {signs} with two positive means, {both} with more than one point in both intervals")


def examples():
    print("Examples")
    for d, o, J in ((13, (15, 17, Fr(31, 2)), Fr(3, 2)), (26109, (26111, Fr(52221, 2), 26112), Fr(207, 2)), (HALF, (Fr(3, 2), 2, Fr(17, 2)), Fr(15, 2))):
        d, o, J = Fr(d), tuple(Fr(x) for x in o), Fr(J)
        print("   ", f"{name(*o)}; {d}; {J}", " ", describe(d, o, J))
    a, b, c, d, J = Fr(15), Fr(31, 2), Fr(17), Fr(13), Fr(3, 2)
    print("    the determinants for 13, 15, 17, 31/2 and 3/2:", interval((a, b, c, d), J, d + 1, a).factor(), interval((a, b, c, d), J, a + 1, c).factor())
    out = []
    for g in range(1, 42):
        d = Fr(g + 6, 2)
        found = extra(d, (d + g, d + g + 2, d + g + 4), Fr(g + 4))
        if g % 2:
            Y = Fr(27 * g ** 4 + 432 * g ** 3 + 2556 * g ** 2 + 6640 * g + 6464, 8)
            assert found.degree() == 1 and found(q(Y)) == 0
            x, y, k, five = means(d, (d + g, d + g + 2, d + g + 4), Fr(g + 4), Y)
            assert five and x > 0 and y > 0
            out.append(g)
        else:
            assert found is None
    print(f"    the family d = (g+6)/2, d+g, d+g+2, d+g+4, J = g+4: one extra state for each odd g <= {out[-1]}, none for even g")


def two_points():
    """g = h = 2: the resultant"""
    a, J, b, Y, j = sp.symbols("a J b Y j")
    C = lambda l: l * (l + 1)
    d, c = a - 2, a + 2
    kappa = C(J) - C(a) - C(b) - C(c) - C(d)
    tau = lambda j: 2 * j ** 4 + kappa * j ** 2 + Y
    link = lambda j: sp.prod([C(j) - C(l) for l in (a, b, c, d)])
    M = sp.expand(tau(a - 1) * tau(a) - link(a - 1))
    P = sp.expand(tau(a + 1) * tau(a + 2) - link(a + 1))
    R = sp.resultant(M, P, Y)
    u, L, v = C(a), C(J), C(b) - C(J) - C(a)
    F = v ** 4 - 2 * v ** 3 - (10 * L + 4 * u) * v ** 2 + (8 * u - 12) * L * v + 12 * L ** 2 * u
    assert sp.expand(R - 48 * u * (2 * a + 1) ** 2 * F) == 0
    print("    g = h = 2: the resultant is 48 C_a (2a+1)^2 times the quartic in the text")


if __name__ == "__main__":
    if len(sys.argv) > 1:
        d, *o, J = [Fr(x) for x in sys.argv[1:]]
        print(describe(d, tuple(o), J))
    else:
        reflected()
        conditions()
        search()
        examples()
        two_points()
