"""The phase for every common spin, the conjecture of README.md. Floating point.

Needs NumPy, SciPy and levels.py from the folder above.  For a common spin J and a
fixed pattern the conjecture gives the low positive levels q of 8T from

    p log(2B+1) - 2 arg Gamma(J+1+ip) + phi_r(p) = pi (j - delta_r/2),   q = 4 r p (2B+1),

for each angular frequency r <= J.  Here phi_r and delta_r are those of "One
Equation for the Five-Spin Strip".  The program prints
  * the relative error of the first three levels on five-spin matrices;
  * the same with 2 log(J+1/2) p in place of 2 arg Gamma, the form for large J;
  * the size at which the two lowest levels of (B-1/2,B,B,B+1) meet for J=3/2.
No error bound is given and no proof uses these numbers.
"""
from math import log, pi
from pathlib import Path
from runpy import run_path
import numpy as np
from scipy.optimize import brentq
from scipy.special import loggamma

L = run_path(str(Path(__file__).resolve().parents[1]/"levels.py"))
block, levels, differences, waves = (L[k] for k in ("block", "levels", "differences", "waves"))

# Offsets of the outer spins from B, doubled.
PATTERNS = ((-1, 0, 0, 0), (0, 0, 0, 0), (-1, 0, 1, 1), (0, 0, 0, 1), (-1, 0, 0, 1),
            (-2, 0, 0, 0), (-1, 0, 0, 2), (0, 0, 1, 1), (-2, 0, 1, 1), (-3, 0, 0, 2))


def phi(r, p, D):
    """arg Q(r+ip) - arg Q(r+i0).  Reflection moves every argument to x >= 1/2."""
    total = 0.
    for s in (r, -r):
        x = 1+s
        total += 2*loggamma(complex(max(x, 1-x), p)).imag
        for d in D:
            x = (1+d+s)/2
            total -= loggamma(complex(max(x, 1-x), p/2)).imag
    return total


def predict(J, B2, o, gamma=True):
    """The first three (q, r, j) of the conjecture; B2 = 2B."""
    D, M, out = differences(o), B2+1, []
    for a, r in waves(o):
        if r > J:
            continue
        end = (lambda p: 2*loggamma(complex(J+1, p)).imag) if gamma else (lambda p: 2*p*log(J+.5))
        goal = a/(2*r)                          # pi (j - delta_r/2)
        p = brentq(lambda p: p*log(M)-end(p)+phi(r, p, D)-goal, 1e-12, 60, xtol=1e-14)
        out.append((4*r*p*M, r, a/(2*pi*r)))
    return sorted(out)[:3]


def main():
    print("  J  offsets               2B      relative error of levels 1, 2, 3    with the logarithm instead")
    worst = 0
    for o in PATTERNS:
        for J2 in ((1, 3, 5) if sum(o) % 2 else (2, 4, 6)):
            errors = []
            for B2 in (20000, 100000 if J2 > 4 else 200000):
                q = levels((J2, B2, o))[1]*2*(B2+1)
                e, f = ([x[0]/y-1 for x, y in zip(predict(J2/2, B2, o, g), q)] for g in (True, False))
                errors.append(e)
                print("%4.1f %-18s %7d   " % (J2/2, " ".join("%g" % (x/2) for x in o), B2)
                      + " ".join("%9.1e" % x for x in e)+"     "+" ".join("%9.1e" % x for x in f), flush=True)
            worst = max(worst, max(map(abs, errors[1])))
    print("Largest error at the larger size: %.1e" % worst)

    o, J2 = (-1, 0, 0, 2), 3

    def apart(B2):
        q = {r: x for x, r, j in predict(J2/2, B2, o) if j == (.5 if r > 1 else 1)}
        return (q[.5]-q[1.5])/(2*(B2+1))

    meet = brentq(apart, 1e5, 1e6)/2
    print("Two lowest levels of (B-1/2,B,B,B+1), J=3/2.  The conjecture makes them meet at B=%.0f." % meet)
    print("       B    sigma(r=1/2)-sigma(r=3/2), conjecture    distance of the two levels, matrix")
    for B in (140000, 160000, 175000, 178500, 182000, 200000, 230000):
        s = levels((J2, 2*B, o))[1]
        print("%8d            %11.7f                          %11.7f" % (B, apart(2*B), s[1]-s[0]), flush=True)


if __name__ == "__main__":
    main()
