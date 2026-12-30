"""Supplementary checks for sharp.tex. All decisions here are exact.

The finite sweep uses leading minors of B^T B built from the raw links.
It does not use the triangular comparison, the choice of row in odd
dimension, or the shooting equations. Spins in the sweep are doubled.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
import runpy
from pathlib import Path

cross = runpy.run_path(str(Path(__file__).with_name("crossing.py")))
U = cross["UNIT"]
logb = cross["log_bounds"]
shoot = cross["shoot"]


def harmonic(n, order=1):
    return sum(F(1, j**order) for j in range(1, n+1))


def margins():
    # Rational bounds used in the tail at M >= 50000.
    assert cross["PI_HI"]*7 < 22*U
    gap = harmonic(2048)
    lo, hi = logb(4096)
    assert F(1156, 10000) < F(lo, U)-gap
    assert F(hi, U)-gap+F(1, 2048) < F(1162, 10000)
    assert harmonic(10, 2)+F(1, 10) < F(165, 100)
    assert harmonic(10, 3)+F(1, 200) < F(1203, 1000)
    lo, hi = logb(50000)
    assert F(108, 10) < F(lo, U) < F(hi, U) < F(109, 10)
    assert F(1156, 10000)-F(4, 50000) > F(115, 1000)
    assert F(1162, 10000)+(F(109, 10)+4)/50000 < F(117, 1000)
    s = F(108, 10)
    w, e = F(146, 1000), F(117, 1000)
    assert F(11, 7)/s < w
    assert (F(11, 7)/s)**2*(2+e*(3+s)) < F(77, 1000)
    cost = 4*(1+F(hi, U))/50001
    assert cost < F(1, 1000)
    assert (2*F(logb(50001)[1], U)+1)*cost < F(23, 1000)
    assert 2*F(1203, 1000)+F(23, 1000) < F(243, 100)
    bound = w*w*(F(2007, 1000)+F(2077, 1000)*(F(243, 200)+e*F(166, 100)))/(1-F(165, 100)*w*w)
    assert bound < F(110, 1000)
    print("Tail margins passed. Bound on E", bound, "< 11/100.")


def links(a, b, c, d):
    # Deliberately use the adjacent pairing (a,b),(c,d).
    pairs = [(b-a, b+a+2), (d-c, d+c+2)]
    low = max(s for s, t in pairs)
    high = min(t for s, t in pairs)
    out = []
    for ell in range(low+1, high):
        s, t = pairs[(ell-pairs[0][0]) % 2]
        val = (t*t-ell*ell)*(ell*ell-s*s)
        assert val % 4 == 0 and val > 0
        out.append(val//4)
    return out


def strictly_above(weights, target, scale):
    # Is every squared positive eigenvalue strictly above target/scale?
    # The last diagonal includes the last subdiagonal in the odd case.
    previous, det = 0, 1
    for k in range(0, len(weights), 2):
        aa = weights[k]
        cc = weights[k+1] if k+1 < len(weights) else 0
        diag = (aa+cc)*scale-target
        prod = aa*weights[k-1]*scale**2 if k else 0
        previous, det = det, diag*det-prod*previous
        if det <= 0:
            return False
    return True


def slices(last):
    scale = 10**16
    even = odd = levels = 0
    preceding = 0
    assert links(1, 2, 2, 2) == [32, 32, 80]
    for d in range(2, last+1):
        expected = (d-1, d, d, d)
        base = links(*expected)
        assert len(base) == 2*d-1
        low, high = 0, (base[0]+base[1])*scale
        assert not strictly_above(base, high, scale)
        while high-low > 1:
            middle = (low+high)//2
            if strictly_above(base, middle, scale):
                low = middle
            else:
                high = middle
        assert preceding < low
        preceding = high
        if d == 2:
            # 72-8 sqrt(41) lies in the same interval.
            assert (72*scale-low)**2 > 64*41*scale**2 > (72*scale-high)**2
        levels += 1
        for a, b, c in combinations_with_replacement(range(1, d+1), 3):
            if (a+b+c+d) % 2 != 1:
                continue
            vals = links(a, b, c, d)
            if not vals:
                continue
            if len(vals) % 2:
                even += 1
            else:
                odd += 1
            if (a, b, c, d) != expected:
                assert strictly_above(vals, high, scale), (a, b, c, d)
    print("Exact leading minors through M =", last, "on", even+odd, "sorted nonzero tuples.")
    print(even, "even chains,", odd, "odd chains,", levels, "distinct increasing minima.")


def bracket(m, factor, digits=10):
    # Certify a decimal enclosure for Q_m*log(m)/m. The supplied factor
    # is just a starting guess in units of 10**(-digits).
    scale = 10**digits
    ll, lh = logb(m)
    def sign(n):
        # Lower bounds on the ratio require a trial q above n*m/(scale*log m).
        qlo = n*m*U*U//(scale*lh)
        qhi = -((-n*m*U*U)//(scale*ll))
        if shoot(m, qhi) > 0:
            return 1
        assert shoot(m, qlo) < 0
        return -1
    assert sign(factor) == 1 and sign(factor+1) == -1
    print("M =", m, "ratio strictly between", factor, "and", factor+1, "divided by", scale)
    if m == 10843:
        assert (factor+1)*U < cross["PI_LO"]*scale
    if m == 10844:
        assert factor*U > cross["PI_HI"]*scale


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    margins()
    slices(48)
    for m, val in [
        (60, 29656431405),
        (4096, 31323806172),
        (10843, 31415923618),
        (10844, 31415930495),
        (16384, 31443905284),
        (65536, 31506457365),
        (262144, 31538653913),
    ]:
        bracket(m, val)


if __name__ == "__main__":
    main()
