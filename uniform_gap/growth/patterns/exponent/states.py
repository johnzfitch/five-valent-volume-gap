"""Theorem 1.4 from the definition of T: five angular momenta of spins 1, B, B, B, B with total spin zero.

Floating point with 60 digits. Needs mpmath. About half a minute for the default spins; `states.py 1/2 1 3/2` runs only these.
No formula of the paper goes into the operator or into the states, only into the comparison. T is applied term by term
with ladder operators. The states of the couplings (23)(45) and (34)(52) come from Clebsch-Gordan coefficients in
the usual phases. No proof uses these numbers.

For every B and every positive level the program compares
  square    the matrix of (2T/A)^2 on the spins (l,l) with (2.1), in the basis with the factor (-1)^l
  moments   the recurrence (1.15), and m_A = 0
  crossing  the formula (1.16) with the sign (-1)^(j-1)
  pairs     the amplitudes of the spins (r-1,r) and (r,r-1) of the pairs 34 and 52 with the last statement of the theorem
and prints the largest errors. The last column is the error of (1.16) without the factor (-1)^l, as a share of the
largest difference of F.
"""
import sys
from fractions import Fraction
from math import factorial

import mpmath as mp

mp.mp.dps = 60
DEFAULT = "1/2 1 3/2 2 5/2 3 7/2 4 5 13/2".split()


def real(q):
    return mp.mpf(q.numerator)/q.denominator


def clebsch(j1, m1, j2, m2, J, M):
    """Racah's sum, with exact integers under the root."""
    if m1+m2 != M or abs(M) > J or not abs(j1-j2) <= J <= j1+j2 or abs(m1) > j1 or abs(m2) > j2:
        return mp.mpf(0)
    fac = lambda q: factorial(int(q))
    root = Fraction(int(2*J+1)*fac(j1+j2-J)*fac(j1-j2+J)*fac(j2-j1+J), fac(j1+j2+J+1))
    root *= fac(J+M)*fac(J-M)*fac(j1-m1)*fac(j1+m1)*fac(j2-m2)*fac(j2+m2)
    total = Fraction(0)
    for k in range(int(j1+j2-J)+1):
        parts = [k, j1+j2-J-k, j1-m1-k, j2+m2-k, J-j2+m1+k, J-j1-m2+k]
        if min(parts) >= 0:
            product = 1
            for q in parts:
                product *= fac(q)
            total += Fraction((-1)**k, product)
    return real(total)*mp.sqrt(real(root))


class Space:
    """The vectors of total weight zero, as lists over the weights (m1, ..., m5)."""

    def __init__(self, B):
        self.spin = [Fraction(1)]+[B]*4
        weights = [-B+i for i in range(int(2*B)+1)]
        self.states = [(-(a+b+c+d), a, b, c, d) for a in weights for b in weights for c in weights for d in weights
                       if abs(a+b+c+d) <= 1]
        self.place = {t: i for i, t in enumerate(self.states)}
        self.cache = {}

    def triple(self, v):
        """T v divided by i, for T = J1.(J2 x J3 + J4 x J5). In each term one of the three acts by its weight."""
        half = mp.mpf(1)/2
        terms = ((half, 0, 1, -1), (-half, 0, -1, 1), (-half, 1, 0, -1), (half, 1, -1, 0), (half, -1, 0, 1), (-half, -1, 1, 0))
        out = [mp.mpf(0)]*len(v)
        for value, t in zip(v, self.states):
            if value == 0:
                continue
            for K, L in ((1, 2), (3, 4)):
                for factor, *steps in terms:
                    x, new = value*factor, list(t)
                    for place, step in zip((0, K, L), steps):
                        m, j = t[place], self.spin[place]
                        if step == 0:
                            x *= real(m)
                        elif abs(m+step) <= j:
                            x *= mp.sqrt(real(j*(j+1)-m*(m+step)))
                            new[place] = m+step
                        else:
                            x = 0
                            break
                    if x != 0:
                        out[self.place[tuple(new)]] += x
        return out

    def coupled(self, l, c, order):
        """Two pairs with the spins l and c, coupled to spin one, and then with the first spin to zero."""
        p, q, s, t = order
        B, l, c = self.spin[1], Fraction(l), Fraction(c)

        def C(*a):
            if a not in self.cache:
                self.cache[a] = clebsch(*a)
            return self.cache[a]
        out = []
        for x in self.states:
            mu, nu = x[p]+x[q], x[s]+x[t]
            out.append(C(B, x[p], B, x[q], l, mu)*C(B, x[s], B, x[t], c, nu)*C(l, mu, c, nu, Fraction(1), mu+nu)
                       * (-1)**int(1-mu-nu)/mp.sqrt(3) if abs(mu) <= l and abs(nu) <= c else mp.mpf(0))
        return out


def check(B):
    space, A = Space(B), int(2*B+1)
    n, rows, eps = A-1, range(1, A), mp.mpf(1)/A**2
    L = [r*(1-eps*r*r) for r in range(A+1)]
    mu = [None]+[mp.mpf(2*l+1)/(l*(l+1)) for l in rows]
    source = [space.coupled(l, l, (1, 2, 3, 4)) for l in rows]
    moved = [[2*x/A for x in space.triple(v)] for v in source]
    sign = [None]+[(-1)**l for l in rows]
    D = mp.matrix(n, n)
    square = mp.mpf(0)
    for a in rows:
        for b in rows:
            D[a-1, b-1] = sign[a]*sign[b]*mp.fdot(moved[a-1], moved[b-1])
            formula = mp.mpf(0)
            if a == b:
                formula = 2*(L[a+1]+L[a])/mu[a]
            elif abs(a-b) == 1:
                formula = -2*L[max(a, b)]/mp.sqrt(mu[a]*mu[b])
            square = max(square, abs(D[a-1, b-1]-formula))
    crossed = [(space.coupled(r-1, r, (2, 3, 4, 1)), space.coupled(r, r-1, (2, 3, 4, 1))) for r in rows]
    values, vectors = mp.eigsy(D) if n > 1 else ([D[0, 0]], mp.matrix([[1]]))

    def f(s, l):
        return mp.fprod(l*(l+1)-i*(i+1) for i in range(s))

    def crossing(F, u, j):
        """Moments, the differences of F, the sums over s, and the largest error of (1.16)."""
        m = [sum(mu[l]*f(s, l)*F[l] for l in rows) for s in range(A+2)]
        sums = [sum((-1)**(s-1)*m[s]*r*mp.fprod(r*r-i*i for i in range(1, s))
                    / (factorial(s-1)*factorial(s)*mp.fprod(A*A-i*i for i in range(2, s+1))) for s in range(1, r+1)) for r in rows]
        steps = [F[r]-F[r-1] for r in rows]
        return m, steps, sums, max(abs(d-(-1)**(j-1)*u/(A*A-1)*h) for d, h in zip(steps, sums))

    worst = {"moments": mp.mpf(0), "crossing": mp.mpf(0), "pairs": mp.mpf(0)}
    plain = mp.inf
    for j, i in enumerate(sorted(range(n), key=lambda i: values[i]), 1):
        u = mp.sqrt(values[i])
        x = [None]+[vectors[l-1, i] for l in rows]                      # sum of squares one
        F = [mp.mpf(0)]+[x[l]/mp.sqrt(mu[l]) for l in rows]
        m, steps, sums, error = crossing(F, u, j)
        for s in range(1, A+1):
            t = [u*u*m[s], -4*eps*s*(s+1)*m[s+1], 4*s*s*(1-eps*(2*s*s+2*s+1))*m[s],
                 4*mp.mpf(s)**3*(s-1)*(1-eps*s*s)*m[s-1]]
            worst["moments"] = max(worst["moments"], abs(sum(t))/max(max(map(abs, t)), 1))
        worst["moments"] = max(worst["moments"], abs(m[A]))
        worst["crossing"] = max(worst["crossing"], error)
        state = [sum(sign[l]*x[l]*source[l-1][q] for l in rows) for q in range(len(space.states))]
        for r in rows:
            predicted = mp.sqrt(L[r])/(A*A-1)*abs(sums[r-1])
            amplitudes = [mp.fdot(v, state) for v in crossed[r-1]]
            worst["pairs"] = max(worst["pairs"], abs(sum(amplitudes)), *(abs(abs(a)-predicted) for a in amplitudes))
        if A > 2:
            usual = [mp.mpf(0)]+[sign[l]*F[l] for l in rows]
            _, other, _, error = crossing(usual, u, j)
            _, _, _, error2 = crossing(usual, u, j+1)
            plain = min(plain, min(error, error2)/max(map(abs, other)))
    return [square, *worst.values()], plain


if __name__ == "__main__":
    print("B      levels  square    moments   crossing  pairs     without (-1)^l")
    for text in sys.argv[1:] or DEFAULT:
        errors, plain = check(Fraction(text))
        print(f"{text:<7}{int(2*Fraction(text)):<8}"+"".join(f"{mp.nstr(e, 2):<10}" for e in errors)
              + ("-" if plain == mp.inf else mp.nstr(plain, 2)), flush=True)
