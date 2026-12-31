"""The right end for half-odd J, for the conjecture in conjecture.md.

Needs python-flint, NumPy and SciPy.  For lambda=2k+1 and r=l+1/2 in the right
list of "Which End Is Free?" let R(U) be the free continuation of sin(rt).
Its mass log 2 + f.p. int |R(U)|^2 dU/U is compared with the expression
    -( g(r,|k+1/2|) - psi(r) - psi(r+1) - 2 log 2 )
from the note.  R is a power series in U with finite sums of sines as
coefficients, computed in ball arithmetic.  The integral over U is floating
point, up to 20, 40 and 80, with a tail fitted by least squares.  The last
difference should be small.  There is no error bound.
"""
from flint import arb, arb_poly, ctx
import numpy as np
from scipy.special import digamma

ctx.prec = 900
CASES = ((0, 0), (1, 1), (1, -1), (2, 0), (2, 2), (3, 3))   # (l,k)
ENDS = (20., 40., 80.)
TERMS = 440
NODES, WEIGHTS = np.polynomial.legendre.leggauss(16)


def psi(x):
    return float(digamma(1-x) if abs(x-round(x)) < 1e-12 and x < .5 else digamma(x))


def expected(l, k):
    r, D = l+.5, abs(k+.5)
    g = (psi((1+r+D)/2)+psi((1-r+D)/2))/2
    return -(g-psi(r)-psi(r+1)-2*np.log(2))


def norm_series(l, k):
    """Coefficients of |R(U)|^2 in U, with |R(0)|=1.

    4 dR/dU = int_0^t (-U cos y - lambda) sin y R dy.  Frequencies are doubled.
    """
    zero = arb(0)
    c = [{2*l+1: arb(1)}]
    for n in range(TERMS):
        a = {}
        for f, x in c[n].items():
            y = -x*(2*k+1)/2
            a[f-2] = a.get(f-2, zero)+y
            a[f+2] = a.get(f+2, zero)-y
        for f, x in (c[n-1].items() if n else ()):
            y = -x/4
            a[f-4] = a.get(f-4, zero)+y
            a[f+4] = a.get(f+4, zero)-y
        c.append({f: x/(2*f*(n+1)) for f, x in a.items()})
    waves = {}
    for n, d in enumerate(c):
        for f, x in d.items():
            p = waves.setdefault(abs(f), [zero]*(TERMS+1))
            p[n] += x if f > 0 else -x
    total = arb_poly()
    for p in waves.values():
        total += arb_poly((arb_poly(p)*arb_poly(p)).coeffs()[:TERMS+1])
    return total


def main():
    print("  k    r    expected      difference with U up to 20, 40, 80")
    for l, k in CASES:
        poly = norm_series(l, k)
        c = poly.coeffs()
        f = np.vectorize(lambda U: float(poly(arb(float(U))).mid()))
        value = np.log(2)+float(sum((c[i]/i for i in range(1, len(c))), arb(0)).mid())
        start, out = 1., []
        for end in ENDS:
            edge = np.linspace(start, end, int((end-start)/.75)+2)
            for a, b in zip(edge[:-1], edge[1:]):
                U = (a+b)/2+(b-a)/2*NODES
                value += (b-a)/2*np.dot(WEIGHTS, f(U)/U)
            start = end
            U = np.linspace(.35*end, end, 120)
            M = np.stack([U**-j for j in range(3)], axis=1)
            s = np.linalg.lstsq(M, U*f(U), rcond=None)[0]
            out.append(value+sum(s[j]/(j+1)*end**-(j+1.) for j in range(3))-expected(l, k))
        assert float(poly(arb(ENDS[-1])).rad()) < 1e-30
        print("%3d  %.1f  %9.6f     %9.1e %9.1e %9.1e" % (k, l+.5, expected(l, k), *out))


if __name__ == "__main__":
    main()
