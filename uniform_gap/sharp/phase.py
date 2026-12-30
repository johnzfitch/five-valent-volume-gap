"""Enclose the phase error at selected modes. Standard library only.

The floating point search proposes narrow frequency intervals. The checks
use integer sign enclosures, followed by rational bounds for the phase.
No part of the paper depends on this optional test.
"""
from fractions import Fraction as F
from math import pi
from pathlib import Path
import runpy

c = runpy.run_path(str(Path(__file__).with_name("crossing.py")))
U = c["UNIT"]
PI = F(c["PI_LO"], U), F(c["PI_HI"], U)
D = 10**10


def propose(d, m, k):
    # The shooting values Y_1,...,Y_M,Z_{M+1} have the signs of
    # the leading minors including order 0. See certified_count below.
    p = m+1
    lo, hi = 0., k*pi
    for _ in range(44):
        w = (lo+hi)/2
        y, z = 0., 1.
        changes, sign = 0, True
        for i in range(1, m+1):
            if d == 1:
                y += w*p/(i*(p-i))*z
                z -= w*p/(i*(p+i))*y
            else:
                y += w*(p*p)/(i*(p*p-i*i))*z
                z -= w*(2*i+1)/(2*i*(i+1))*y
            changes += (y > 0) != sign
            sign = y > 0
        changes += (z > 0) != sign
        if changes < k:
            lo = w
        else:
            hi = w
    return round((lo+hi)*D/2)


def certified_count(d, m, num):
    # At frequency num/D, leading determinants through order i<M are
    # Y_(i+1)/(w*rho_1*...*rho_(i+1)); the final one is
    # Z_(M+1)/(rho_1*...*rho_M). This follows by the first-difference
    # equations and tridiagonal expansion. All factors removed are
    # positive. With no zero leading minor, the number of negative
    # pivots counts the squared frequencies strictly below the trial.
    p = m+1
    yl = yh = 0
    zl = zh = U
    sign, changes = True, 0
    for i in range(1, m+1):
        if d == 1:
            a, b = num*p, D*i*(p-i)
            e, f = num*p, D*i*(p+i)
        else:
            a, b = num*p*p, D*i*(p*p-i*i)
            e, f = num*(2*i+1), D*2*i*(i+1)
        yl += (a*zl)//b
        yh -= (-a*zh)//b
        zl += (-e*yh)//f
        zh -= (e*yl)//f
        assert yl > 0 or yh < 0, ("Y", i)
        changes += (yl > 0) != sign
        sign = yl > 0
    assert zl > 0 or zh < 0, "Z"
    return changes+int((zl > 0) != sign)


def atan(x):
    # Enclose arctan for a nonnegative rational, reducing to <= 1/2.
    if x > 2:
        lo, hi = atan(1/x)
        return PI[0]/2-hi, PI[1]/2-lo
    if x > F(1, 2):
        lo, hi = atan(abs((x-1)/(x+1)))
        if x < 1:
            lo, hi = -hi, -lo
        return PI[0]/4+lo, PI[1]/4+hi
    a, b = x.numerator, x.denominator
    power, den, lower, upper = U*a, b, 0, 0
    for j in range(64):
        bot = (2*j+1)*den
        lower += power//bot
        upper -= (-power)//bot
        power *= -a*a
        den *= b*b
        if abs(power) <= den:
            # Alternating series, next omitted term at most one unit.
            return F(lower-1, U), F(upper+1, U)
    raise ArithmeticError("atan did not converge")


def shift(x):
    assert 0 < x < 10
    # After n terms sum the cubic part by integral comparison and
    # bound the entire alternating remainder by the fifth-power tail.
    n = 1024
    low = high = 0
    for j in range(1, n+1):
        t = x/j
        l, h = atan(t)
        low += ((l-t)*U)//1
        high -= ((t-h)*U)//1
    return (F(low, U)-x**3/(6*n*n),
            F(high, U)-x**3/(6*(n+1)**2)+x**5/(20*n**4))


def log_int(n):
    return tuple(F(t, U) for t in c["log_bounds"](n))


def gamma():
    # By integrating (t-j)/t^2 over [j,j+1], its integral is at least
    # 1/(2(j+1)^2) and at most (1/j-1/(j+1))/2 by convexity of 1/t.
    # Thus H_n-log(n)-gamma lies in [1/(2(n+1)),1/(2n)].
    n = 100000
    h = sum(U//j for j in range(1, n+1))
    lo, hi = log_int(n)
    return F(h, U)-hi-F(1, 2*n), F(h+n, U)-lo-F(1, 2*n+2)


def residual(d, m, k, g):
    mid = propose(d, m, k)
    assert certified_count(d, m, mid-2) == k-1
    assert certified_count(d, m, mid+2) == k
    wl, wh = F(mid-2, D), F(mid+2, D)
    l, h = log_int(m)
    l += g[0]-(2-d)*log_int(2)[1]
    h += g[1]-(2-d)*log_int(2)[0]
    assert l > 0
    # S is decreasing on the positive axis, term by term.
    s1 = (shift(wh/d)[0], shift(wl/d)[1])
    s2 = (shift(2*wh/d)[0], shift(2*wl/d)[1])
    a = F(2*k-1, 2)
    lower = wl*l+(4+d)*s1[0]-2*s2[1]-a*PI[1]
    upper = wh*h+(4+d)*s1[1]-2*s2[0]-a*PI[0]
    assert lower <= upper
    return lower, upper


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    g = gamma()
    print("Rigorous absolute error bounds for (1.3) in units of 10^-9.")
    print("d    M        k=1        k=2        k=3        k=5")
    for d in [1, 2]:
        previous = None
        for m in [64, 512, 4096, 32768]:
            caps = []
            for k in [1, 2, 3, 5]:
                lo, hi = residual(d, m, k, g)
                caps.append(-((-10**9*max(abs(lo), abs(hi)))//1))
            print(f"{d} {m:5d}", "".join(f"{v:11d}" for v in caps))
            if previous is not None:
                assert all(a < b for a, b in zip(caps, previous))
            previous = caps
