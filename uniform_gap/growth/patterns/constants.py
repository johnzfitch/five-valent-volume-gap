"""Exact checks for the conjecture in conjecture.md. Needs SymPy.

For a level with angular frequency r and pair-sum differences D1, D2, D3 put
    g(r,D) = ( psi((1+r+D)/2) + psi((1-r+D)/2) )/2,    k(r) = -psi(r)-psi(r+1),
with the finite part of psi at a pole.  The conjecture for the length lost is
    C = g(r,D1) + g(r,D2) + g(r,D3) + 2 k(r).
It would follow if the two ends contributed separately
    left   g(r,n-m) + g(r,n+m) + k(r) + 2 log 2,
    right  g(r,D) + k(r) - 2 log 2.
This program compares these two expressions with the masses of the waves that
are free at an end, in exact arithmetic.  On the left the squared norm is
recovered from its power series.  That the numerator ends is seen on at least
ten further coefficients and not proved.  Nothing here proves the conjecture.
"""
from fractions import Fraction as F
from math import comb
import sympy as sp

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
q, v = sp.symbols("q v", positive=True)


def rat(x):
    x = F(x)
    return sp.Rational(x.numerator, x.denominator)


def psi(x):
    x = rat(x)
    return sp.digamma(1-x) if x.is_integer and x <= 0 else sp.digamma(x)


def g(r, D):
    r, D = F(r), F(D)
    return (psi((1+r+D)/2)+psi((1-r+D)/2))/2


def k(r):
    return -psi(r)-psi(F(r)+1)


def vanishes(e):
    return sp.simplify(sp.expand_log(sp.expand_func(e), force=True)) == 0


# ---------------------------------------------------------------- left end
def left_mass(r, m, n):
    """Integral over s of 1-|P_r(s)|^2 for the free solution P_r of paper 2.

    With q=e^{-s} the potential is sum_k v_k q^k sin(kt).  Then P_r is a power
    series in q whose coefficients are finite sums of sines, and |P_r|^2 is a
    rational function of q with denominator (1+q)^a (1+q^2)^b.
    """
    r, n = F(r), F(n)
    a = 4*m-3 if n.denominator == 2 else 0
    b = int(2*(m+n))-3
    N = a+2*b+int(2*r)+12
    al, be = 1-4*m*m, 4*n*n-1
    pot = [0]+[j*(al+(-1)**(j+1)*be) for j in range(1, N+1)]
    c = [{r: F(1)}]
    for i in range(1, N+1):
        s = {}
        for j in range(1, i+1):
            for f, x in c[i-j].items():
                y = pot[j]*x/2
                s[f-j] = s.get(f-j, 0)+y
                s[f+j] = s.get(f+j, 0)-y
        assert s.get(F(0), 0) == 0
        c.append({f: x/(2*i*f) for f, x in s.items() if x})
    fold = []
    for s in c:
        e = {}
        for f, x in s.items():
            e[abs(f)] = e.get(abs(f), 0)+(x if f > 0 else -x)
        fold.append(e)
    w = [sum(x*fold[p-i].get(f, 0) for i in range(p+1) for f, x in fold[i].items())
         for p in range(N+1)]
    for step, times in ((1, a), (2, b)):
        for _ in range(times):
            w = [w[i]+(w[i-step] if i >= step else 0) for i in range(N+1)]
    last = max(i for i in range(N+1) if w[i])
    assert N-last >= 10, "the numerator does not end"
    norm = sum(rat(x)*q**i for i, x in enumerate(w))/((1+q)**a*(1+q*q)**b)
    f = sp.apart(sp.cancel((1-norm)/q), q)
    return sp.integrate(f, (q, 0, 1)), norm, N-last


def left():
    done = {1: 0, 2: 0}
    for m in range(1, 5):
        for n2 in range(2*m, 2*m+5):
            n = F(n2, 2)
            for r in sorted({abs(n-m+1+2*j) for j in range(m)}):
                mass, norm, _ = left_mass(r, m, n)
                assert vanishes(mass-(g(r, n-m)+g(r, n+m)+k(r)+2*sp.log(2)))
                done[n.denominator] += 1
                if m == 1 and n2 <= 4:
                    print("  m=1 n=%s r=%s  |P|^2 = %s  mass %s"
                          % (n, r, sp.factor(norm), sp.simplify(mass)))
    print("PASS. Left end, m<=4, n<=m+2: %d cases with integral J, %d with half-odd J."
          % (done[1], done[2]))


# --------------------------------------------------------------- right end
# A number a + b log 2 is the pair (a,b).
def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def mul(c, x):
    return c*x[0], c*x[1]


def log_minus(j):
    """Integral of a^j log(1-a) over [-1,1]."""
    x = (F(0), F(0))
    for i in range(j+1):
        z = F(comb(j, i)*(-1)**i*2**(i+1), i+1)
        x = add(x, (-z/(i+1), z))
    return x


def power(j):
    return F(2, j+1) if j % 2 == 0 else F(0)


def log_square(i, j):
    """Integral of a^i b^j log|a-b| over the square [-1,1]^2."""
    plus = lambda l: mul((-1)**l, log_minus(l))
    s = add(log_minus(i), mul(-1, log_minus(i+j+1)))
    s = add(s, add(mul((-1)**j, plus(i)), plus(i+j+1)))
    return add(mul(F(1, j+1), s),
               (-F(1, j+1)*sum(power(l)*power(i+j-l) for l in range(j+1)), F(0)))


def trig(i, j):
    """Integral of sin^(2i) cos^(2j) over [0,pi], divided by pi."""
    return F(comb(2*i, i)*comb(2*j, j), comb(i+j, i)*4**(i+j))


def trig_log(i, j):
    """The same with the factor log(sin)."""
    s = sum(F(2, 2*l-1) for l in range(1, i+1))-sum(F(1, l) for l in range(1, i+j+1))
    return mul(trig(i, j)/2, (s, F(-2)))


def chord(D, j):
    """(p+iv)^D (p^2+v^2)^j as {(power of p, power of v): (re, im)}."""
    P = {}
    for a in range(D+1):
        c = comb(D, a)
        x, y = ((c, 0), (0, c), (-c, 0), (0, -c))[a % 4]
        for b in range(j+1):
            key = D-a+2*(j-b), a+2*b
            old = P.get(key, (0, 0))
            P[key] = old[0]+comb(j, b)*x, old[1]+comb(j, b)*y
    return P


def right_mass(r, D):
    """log 2 + finite part of the integral of |R_r|^2 dU/U, integral J.

    R_r is a combination of the integrals over chords in paper 2, Lemma 3.1.
    The integral over U is -gamma-log(|p-p'|/2) for each pair of points.  The
    imaginary part of the product of the two weights is odd in v and drops out.
    """
    top = (r-D-1)//2
    trace = []
    for j in range(top+1):
        e = sum((x+sp.I*y)*sp.Rational(2, a+1)*(1-v**2)**(a//2)*v**b
                for (a, b), (x, y) in chord(D, j).items() if a % 2 == 0)
        trace.append(sp.expand(e/sp.I**D))
    un = sp.symbols("c0:%d" % (top+1))
    e = sp.expand(sum(u*t for u, t in zip(un, trace))-sp.chebyshevu(r-1, v))
    sol = sp.solve(sp.Poly(e, v).coeffs(), un, dict=True)[0]
    P = {}
    for j in range(top+1):
        s = F(int(sol[un[j]].p), int(sol[un[j]].q))
        for key, (x, y) in chord(D, j).items():
            old = P.get(key, (F(0), F(0)))
            P[key] = old[0]+s*x, old[1]+s*y
    S, norm = (F(0), F(0)), F(0)
    for (a, b), (x, y) in P.items():
        for (a2, b2), (x2, y2) in P.items():
            re = x*x2+y*y2
            if not re or (a+a2) % 2 or (b+b2) % 2:
                continue
            i, j = (a+a2+2)//2, (b+b2)//2
            box = power(a)*power(a2)
            norm += re*box*trig(i, j)
            S = add(S, mul(re*trig(i, j), log_square(a, a2)))
            S = add(S, mul(re*box, trig_log(i, j)))
    assert norm == F(1, 2)
    S = mul(2, S)
    return rat(-S[0])+rat(2-S[1])*sp.log(2)-sp.EulerGamma


def right():
    done = 0
    for D in range(7):
        for r in range(D+1, D+10, 2):
            mass = right_mass(r, D)
            assert vanishes(-mass-(g(r, D)+k(r)-2*sp.log(2)))
            done += 1
            if D < 2 and r == D+1:
                print("  D=%d r=%d  mass %s" % (D, r, mass))
    print("PASS. Right end, integral J, D<=6: %d cases." % done)


# ------------------------------------------------- the resulting constants
def table():
    h = F(1, 2)
    rows = ((0, 0, 0, 0), (-h, 0, 0, h), (-h, 0, h, 1), (-1, 0, 0, 1), (0, 0, 1, 1),
            (-1, 0, 0, 0), (0, 0, 0, 1), (-h, 0, 0, 3*h),
            (-h, 0, 0, 0), (-h, 0, h, h), (-h, 0, 0, 1))
    print("Offsets from B, differences D, leading number a, frequency r, conjectured limit of a/sigma_1-L")
    for o in rows:
        D = sorted(abs(s) for s in (o[0]+o[1]-o[2]-o[3], o[0]+o[2]-o[1]-o[3], o[0]+o[3]-o[1]-o[2]))
        if F(D[0]).denominator == 1:
            free = lambda r: sum(r-d-1 >= 0 and (r-d-1) % 2 == 0 for d in D)
            best = min((r if free(r) % 2 else 2*r, -r) for r in range(1, 5))
            a, r = best[0], -best[1]
        else:
            x = list(map(F, o))
            i = [i for i in range(4) if sum((x[i]-y).denominator == 2 for y in x) == 3][0]
            p0 = x.pop(i)
            shifts = [sum(x)-2*p-p0-h for p in x]
            a, r = (h if sum(s >= 0 for s in shifts) % 2 else 1), h
        C = sum(g(r, d) for d in D)+2*k(r)
        lim = sp.simplify(sp.expand_log(sp.expand_func(-C), force=True))
        print("  (%s)  D=(%s)  a=%s pi  r=%s  %s = %.6f"
              % (", ".join(map(str, o)), ", ".join(map(str, D)), a, r, lim, float(lim)))


if __name__ == "__main__":
    left()
    right()
    table()
