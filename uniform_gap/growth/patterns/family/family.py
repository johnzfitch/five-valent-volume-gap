"""Checks for "An Infinite Family of Extra States". Everything is done with fractions.

The matrix of the operator D on an interval is tridiagonal, and only its diagonal and the products of opposite entries matter.
All numbers in the loops are exact."""
from fractions import Fraction as F
import sys
if not __debug__: raise RuntimeError("Enable assertions.")
half = F(1, 2)
def C(l): return l*(l+1)
def det(lo, n, spins, J, X, Y):
    """Determinant of D on lo, lo+1, ..., lo+n-1 and its derivatives with respect to X and Y."""
    kap = C(J)-sum(map(C, spins)); p = (F(1), F(0), F(0)); o = (F(0),)*3
    for i in range(n):
        s = lo+i; t = -(2*s**4+kap*s*s+X*s+Y); link = F(1)
        if i:
            for r in spins: link *= C(s-1)-C(r)
        q = (t*p[0]-link*o[0], t*p[1]-s*p[0]-link*o[1], t*p[2]-p[0]-link*o[2]); o, p = p, q
    return p
def poch(x, k):
    v = F(1)
    for i in range(k): v *= x+i
    return v
def moment(g, u, v, p, q):       # E (UV-PQ)^g for gamma variables with these shapes
    s = F(0); b = 1
    for i in range(g+1): s += (-1)**i*b*poch(u, g-i)*poch(v, g-i)*poch(p, i)*poch(q, i); b = b*(g-i)//(i+1)
    return s
def signed(d, g, b, J):
    """The signed weights of Section 4 at a zero D_g = 0: returns S_0, S_1, W'(0) and the last weight."""
    G = C(b)+C(d)-C(J); c = d+g+1; o, p = F(0), F(1); w = []; den = F(1)
    for k in range(g):
        assert p > 0                                       # D_k > 0 for k < g
        w.append((-1)**k*p*p/den); den *= (k+1)*(b-d-1-k)*(2*d+2+k)*(b+d+2+k)
        o, p = p, (G-2*(d+k+1)**2)*p+k*(b-d-k)*(b+d+k+1)*(2*d+k+1)*o
    assert p == 0
    j = [d+1+k for k in range(g)]; s = [x/(c*c-t*t) for x, t in zip(w, j)]
    return sum(s), sum(x*t for x, t in zip(s, j)), sum(x*t for x, t in zip(w, j)), w[-1]
def convex(d, g, b, J):
    S0, S1, W1, last = signed(d, g, b, J); a = d+g; c = a+1
    assert c*S0 > S1 > W1/(2*c*c) > 0 and 2*C(J)*W1 == (C(a)-C(d))*(C(b)-C(a))*last
    return S0, S1, W1

def sec1():
    n = 0
    for dd in range(1, 9):
        for g in range(1, 7):
            for h in range(2, 7):
                for bb in range(dd+3, dd+2*g+2*h+8):
                    d, b = F(dd, 2), F(bb, 2); a = d+g; c = a+h; J = b-d+h-2
                    if (bb-dd) % 2 == 0 and b < c: continue
                    Y0 = 2*(d+1)*(a+1)*c*b; Y1 = 2*(d+half)*(a+half)*(c+half)*(b+half)
                    new = (d+half, a+half, c-half, b-half)
                    for lam in range(-3, g+h-2):
                        assert det(d+1, g, (d, a, c, b), J, 0, Y0+lam)[0] == det(d+half+1, g, new, J+1, 0, Y1+lam)[0]
                        assert det(a+1, h, (d, a, c, b), J, 0, Y0+lam)[0] == -lam*det(a+half+1, h-1, new, J+1, 0, Y1+lam)[0]
                    assert det(d+1, g, (d, a, c, b), J, 0, Y0)[0] != 0; n += 1
    print("Theorem 1.4: both identities as polynomials in %d cases" % n)

def two(d, g, v):
    """Theorem 1.2: spins d, a, a+2, b = a+1+v, J = b-d. Returns Q and the two means if there is an exception."""
    a = d+g; b = a+1+v; J = b-d; sp = (d, a, a+2, b)
    l = 2*(g+1)*(a+2)*(2*a+3+v); r = 2*v*(a+1)*(a+d+2); Y = 2*(d+1)*(a+1)*(a+2)*b-l-r
    P = det(a+1, 2, sp, J, F(0), Y); M = det(d+1, g, sp, J, F(0), Y); assert P[0] == 0
    zero = moment(g, 2*d, v, F(3), g+v+3) == 0; assert zero == (M[0] == 0)
    if not zero: return None
    mi, mh = M[1]/M[2], P[1]/P[2]; c0 = a+F(3, 2)
    S0, S1, W1 = convex(d+half, g, b-half, J+1)
    assert mh == ((a+1)*r+(a+2)*l)/(l+r) and mi == (mh/c0*S1-(J+2)/(l+r)*W1)/S0 > 0 and mh > 0
    dif = 2*d*d*(g+v-1)+2*d*(2*g*g+2*g*v+3*g+v-1)+2*g**3+2*g*g*v+8*g*g+6*g*v+(19*g+7*v+5)/2
    assert (l+r)*mh-2*c0**3*(J+2) == c0*dif > 0
    return Y/2, mi, mh

def sec2(top=101):
    for g in range(1, top+1):
        z = two(F(g+6, 2), g, F(3)); q = F(27*g**4+432*g**3+2556*g*g+6640*g+6464, 16)
        assert (z is None) == (g % 2 == 0)
        if z: assert z[0] == q
        if g in (1, 3, 5, 7, 41, 101): print("   g = %d: outer spins %s, %s, %s, %s, J = %d, Q = %s, means %.5f and %.5f" % (g, F(g+6, 2), F(3*g+6, 2), F(3*g+10, 2), F(3*g+14, 2), g+4, q, z[1], z[2]))
    print("Theorem 1.1: all g up to", top)

def sec3(top=40, gmax=15):
    found = []; n = 0
    for dd in range(1, 2*top+1):
        for g in range(1, gmax+1, 2):
            d = F(dd, 2)
            for vv in range(1, 4*top+1):
                n += 1; v = F(vv, 2)
                if moment(g, 2*d, v, F(3), g+v+3) == 0: found.append((g, d, v, two(d, g, v)))
    both = 0
    for g in range(1, 9):
        for dd in range(1, 31):
            for vv in range(1, 31): two(F(dd, 2), g, F(vv, 2)); both += 1
    print("Theorem 1.2: the moment is zero if and only if the two determinants have a common zero, in %d cases with g <= 8, d, v <= 15" % both)
    print("Theorem 1.2: d <= %d, odd g <= %d, v <= %d: %d cases, %d exceptions" % (top, gmax, 2*top, n, len(found)))
    for g, d, v, z in found:
        a = d+g; print("   g = %d: d = %s, a = %s, c = %s, b = %s, J = %s, Q = %s, means %s, %s%s" % (g, d, a, a+2, a+1+v, a+1+v-d, z[0], *(("%.5f" % t) for t in z[1:]), "  (the family)" if v == 3 and 2*d == g+6 else ""))

def sec4():
    n = 0
    for g in range(1, 42, 2):
        for r in range(0, 12):
            convex(F(g+1+3*r, 2), g, F(g+1+3*r, 2)+g+1+r, F(g+1+2*r)); n += 1
    m = 0
    for g in range(3, 12, 2):                                # all zeros with half-integral data in a box
        for dd in range(0, 41):
            for vv in range(1, 61):
                d, v = F(dd, 2), F(vv, 2); b = d+g+v
                lo, hi = 0, dd                                # J = b-d+i, 0 <= i <= 2d; the moment decreases in i
                while lo < hi:
                    i = (lo+hi)//2; x = moment(g, 2*d-i+1, v, b-d+i+1, F(i+1))
                    if x > 0: lo = i+1
                    else: hi = i
                i = lo
                if moment(g, 2*d-i+1, v, b-d+i+1, F(i+1)) == 0: convex(d, g, b, b-d+i); m += 1
    print("Corollary 1.6 and the identity (4.8): %d exchange zeros, and all %d zeros with odd 3 <= g <= 11, d <= 20, v <= 30" % (n, m))

if __name__ == "__main__":
    sec1(); sec2(); sec3(); sec4()
