"""Exact tests of Theorem 1.6. No proof uses them.

First part: the corrections of the squared level from the equation on the list of exponents, as
Laurent series in delta, p = -d/2+delta. Second part: both families from the two-end recursion of
'The Mirror Image of the Low Levels' (../mirror/orders.py). Exact arithmetic."""
import itertools, os, sys
from fractions import Fraction as Fr
from math import comb, factorial
here = os.path.dirname(os.path.abspath(__file__))

class Laurent:                                   # sum_{k<n} c[k] delta^(v+k), known below delta^(v+n)
    N = 16
    def __init__(s, c, v=0, n=None):
        c = [Fr(x) for x in c]; n = Laurent.N if n is None else n; c = (c+[Fr(0)]*n)[:n]
        while c and c[0] == 0 and n > 1: c = c[1:]; v += 1; n -= 1
        s.c, s.v, s.n = c, v, n
    def __add__(a, b):
        b = b if isinstance(b, Laurent) else Laurent([b]); v = min(a.v, b.v); n = min(a.v+a.n, b.v+b.n)-v
        return Laurent([(a.c[k+v-a.v] if 0 <= k+v-a.v < a.n else 0)+(b.c[k+v-b.v] if 0 <= k+v-b.v < b.n else 0) for k in range(n)], v, n)
    def __mul__(a, b):
        if not isinstance(b, Laurent): return Laurent([x*b for x in a.c], a.v, a.n)
        n = min(a.n, b.n); return Laurent([sum(a.c[i]*b.c[k-i] for i in range(k+1)) for k in range(n)], a.v+b.v, n)
    def __sub__(a, b): return a+b*(-1)
    def inv(a):
        out = []
        for k in range(a.n): out.append(((1 if k == 0 else 0)-sum(a.c[i]*out[k-i] for i in range(1, k+1)))/a.c[0])
        return Laurent(out, -a.v, a.n)

def corrections(xyz, d, top):
    """lambda_1..lambda_top near E = -d^2"""
    al, r, h = (Fr(abs(x), 2) for x in xyz); rho = r*r+al*al; L = Laurent
    def s(i): return L([Fr(2*i-d, 2), 1])
    def b(s): return (s+h)*(s+h+1)*4
    def a(s): return (s-L([r]))*(s-L([r+1]))*((s-L([1]))*(s-L([1]))-L([al*al]))*(-4)
    def low(s): t = s-L([r+1-h]); return t*t     # a_s is multiplied by 1-eps*low(s)
    def d1(s):
        u = s-L([r]); chi = u*(u-L([1]))
        return (s*s*4+(4*h*h-2))*chi+(s*s-L([rho]))*(4*h*h)-a(s+1)*(Fr(1, 2)+h)-a(s)*(Fr(1, 2)-h)
    c = [{0: L([1])}]; lam = [None]; zero = L([0], 0, 40)
    c0 = c[0]
    for i in range(-1, -top-1, -1): c0[i] = a(s(i+1))*c0[i+1]*(L([4*i*(i-d), 8*i])).inv()
    for j in range(1, top+1):
        new = {}
        for i in range(j, j-top-1, -1):
            rhs = zero
            if i-1 in c[j-1]: rhs = rhs+b(s(i-1))*c[j-1][i-1]
            if i in c[j-1]: rhs = rhs+d1(s(i))*c[j-1][i]
            if i+1 in new: rhs = rhs+a(s(i+1))*new[i+1]
            if i+1 in c[j-1]: rhs = rhs-a(s(i+1))*low(s(i+1))*c[j-1][i+1]
            for k in range(1, j):
                if i in c[j-k]: rhs = rhs-lam[k]*c[j-k][i]
            if i < 0: rhs = rhs-lam[j]*c[0][i]
            if i == 0: lam.append(rhs); new[0] = L([0], 0, 40)
            else: new[i] = rhs*(L([4*i*(i-d), 8*i])).inv()
        c.append(new)
    return lam[1:]

def law(xyz, d):
    count = lambda a: 0 if a > d or (a-d) % 2 else 1 if a == d else 2
    m = sum(count(abs(x)) for x in xyz)
    if m > 1: return m, None, None
    al, r, h = (Fr(abs(x), 2) for x in xyz); U = Fr(1)
    for i in range(d):
        s = Fr(2*i-d, 2); U *= -16
        for w in (s+h, s+1+h, s-r, s+1-r, s-al, s+al): U *= w if w else 1
    for i in range(1, d): U /= (4*i*(i-d))**2
    return (0, d, 4*U) if m == 0 else (1, 2*d, U*U/(16*d*d))
def half(b):                                     # binomial(1/2, b)
    r = Fr(1)
    for i in range(b): r *= (Fr(1, 2)-i)/(i+1)
    return r
def logs(b):                                     # [v^b] log((1+sqrt(1+v))/2)
    return -Fr(comb(2*b, b)*(-1)**b, 4**b)/(2*b)

def first(top, size):
    seen = {0: 0, 1: 0, 2: 0}
    for xyz in itertools.combinations_with_replacement(range(size+1), 3):
        for d in range(1, top+1):
            m, N, c = law(xyz, d)
            for perm in {xyz, xyz[1:]+xyz[:1], xyz[2:]+xyz[:2]}:
                lam = corrections(perm, d, top)
                for j, x in enumerate(lam, 1):
                    x = x if any(x.c) else Laurent([0], 0, 1); order = max(0, -x.v); q = j//N if N else 0
                    assert order <= max(0, 2*q-1), (perm, d, j, order)
                    if q and q*N == j: assert order == 2*q-1 and x.c[0]*(4*d)**(2*q-1) == half(q)*(c/4)**q, (perm, d, j)
            seen[min(m, 2)] += 1
    return seen
if __name__ == '__main__':
    print('squared level through order 6, |x|,|y|,|z| up to 5, d up to 6, each in three orders:')
    s = first(6, 5); print('  the law holds in all cases: %d with no zero, %d with one, %d with at least two' % (s[0], s[1], s[2]), flush=True)
    sys.path.insert(0, os.path.join(here, '..', 'mirror'))
    from orders import coeffs, E
    import sympy as S
    def pole(f, d):
        a, b = S.cancel(f).as_numer_denom(); k = 0
        while b.subs(E, -d*d) == 0: b = S.div(b, E+d*d, E)[0]; k += 1
        return k, S.cancel((a/b).subs(E, -d*d)) if k else 0
    for top, x, y, z in ((3, 0, 0, 0), (4, 1, 3, 2), (3, 2, 4, 6), (3, 1, 1, 4), (3, 3, 5, 6), (3, 3, 3, 1)):
        e, F = coeffs(top, x, y, z); line = []
        for d in range(1, top+1):
            m, N, c = law((x, y, z), d)
            for j in range(1, top+1):
                (i, u), (k, w) = pole(e[j], d), pole(F[j], d); q = j//N if N else 0
                assert i <= max(0, 2*q-1) and k <= 2*q
                if q and q*N == j:
                    assert i == 2*q-1 and k == 2*q and Fr(int(u.p), int(u.q)) == half(q)*(c/4)**q and Fr(int(w.p), int(w.q)) == -Fr(2-m, 2*d)*logs(q)*(c/4)**q
                    line.append('E=-%d at order %d: %s and %s' % (d*d, j, u, w))
        print('level and phase, (x,y,z) = (%d,%d,%d), through order %d: %s' % (x, y, z, top, '; '.join(line) or 'no pole'), flush=True)
