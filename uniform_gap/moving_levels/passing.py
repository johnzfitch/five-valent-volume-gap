"""Section 6.5 of "How the Levels Move When the Spins Change": the spins A = B = C = 2 with kappa = 0.
Exact: the product of the squares of the moving eigenvalues and the next symmetric function are computed as polynomials in s
from the links (6.1), with fractions only. Nothing is taken from another program."""
from fractions import Fraction as F
if not __debug__: raise RuntimeError("Enable assertions.")
A = B = C = 2; kappa = 0

def quotient(x, n):       # gamma(x+n)/gamma(x) for an integer n, by gamma(t+1) = gamma(t) (t+1)/(t+1/2)
    v = F(1)
    for i in range(n): v *= (x+i+1)/(x+i+F(1, 2))
    for i in range(-n): v *= (x-i-F(1, 2))/(x-i)
    return v
def weight(l, g, s):
    """The weight W of (6.2) divided by pi for odd r, and multiplied by pi for even r. With gamma(0) = pi^(-1/2), gamma(1/2) = pi^(1/2)/2
    and gamma(t) gamma(t+1/2) = t+1/2 this is a rational function of s."""
    r, t = l+g, l-g
    if r % 2 == 0: return 4*quotient(F(0), r//2)*quotient(F(0), t//2)*quotient((s+1)/2, r//2)*quotient(s/2, -(t//2))*(s+1)/2
    h = F(1, 2); big = (s/2+1)*(s/2)/((s+1)/2)          # gamma(s/2+1) gamma((s-1)/2)
    return 4*quotient(h, (r-1)//2)*quotient(h, (t-1)//2)/4*quotient(s/2+1, (r-1)//2)*quotient((s-1)/2, -((t-1)//2))*big
def square(s):
    """The square of the matrix A(s) on the colour with odd r, in a basis with rational entries."""
    D = s/2-kappa; site = [(l, g) for l in range(C-B, B+C+1) for g in range(-A-kappa, A-kappa+1) if abs(g) <= l]
    w = {i: weight(*i, s) for i in site}
    def up_x(l): return F(((B+C+1)**2-l*l)*(l*l-(C-B)**2), 4*l*l-1)
    def up_y(g): k = s/2+g; return ((A+D+1)**2-k*k)*(k*k-(D-A)**2)/(4*k*k-1)
    def z(i, j):           # Z after a diagonal change of basis: the link down is 1, the link up is the square
        (l, g), (p, q) = i, j
        if g == q and p == l+1: return F(1)
        if g == q and p == l-1: return up_x(l)
        if l == p and q == g+1: return F(1)
        if l == p and q == g-1: return up_y(g)
        return F(0)
    odd = [i for i in site if (i[0]+i[1]) % 2]; even = [i for i in site if (i[0]+i[1]) % 2 == 0]
    for i, j in ((i, j) for i in odd for j in even if z(i, j)):    # the links (6.1)
        r0, t0 = min(sum(i), sum(j)), min(i[0]-i[1], j[0]-j[1]); assert w[i]*w[j] == (r0+1)*(t0+1)*(s+r0+2)*(s-t0)
    return [[4*sum(z(i, m)*w[m]*z(m, j) for m in even)*w[j] for j in odd] for i in odd]
def charpoly(M):           # coefficients of det(1+yM) in y, by the traces of powers
    n = len(M); P = [[F(int(i == j)) for j in range(n)] for i in range(n)]; t = []
    for _ in range(n):
        P = [[sum(P[i][k]*M[k][j] for k in range(n)) for j in range(n)] for i in range(n)]; t.append(sum(P[i][i] for i in range(n)))
    e = [F(1)]
    for k in range(1, n+1): e.append(sum((-1)**(i-1)*e[k-i]*t[i-1] for i in range(1, k+1))/k)
    return e
def fit(xs, ys):           # interpolation, coefficients from the lowest degree
    n = len(xs); c = list(ys)
    for j in range(1, n):
        for i in range(n-1, j-1, -1): c[i] = (c[i]-c[i-1])/(xs[i]-xs[i-j])
    p = [F(0)]
    for i in range(n-1, -1, -1):
        p = [(p[k-1] if k else 0)-xs[i]*(p[k] if k < len(p) else 0) for k in range(len(p)+1)]; p[0] += c[i]
    while p and p[-1] == 0: p.pop()
    return p
ev = lambda p, x: sum(c*x**i for i, c in enumerate(p))
xs = []; last = []; before = []
for i in range(22):
    s = F(4)+F(2*i+1, 3); e = charpoly(square(s)); xs.append(2*(s+1)); last.append(e[-1]); before.append(e[-2])
E8, E7 = fit(xs, last), fit(xs, before)
print("Number of squares:", len(square(F(13, 3))), " degrees in x = 2(s+1):", len(E8)-1, len(E7)-1)
P = [-6330420224, 1889781504, -172597120, 5329632, -64316, 251]
def mul(p, q):
    r = [F(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i+j] += a*b
    return r
T = [F(1)]
for c in (4, 36, 100): T = mul(T, [F(-c), F(0), F(1)])
T = mul(T, [F(P[i//2]) if i % 2 == 0 else F(0) for i in range(11)])
assert len(T) == len(E8) and all(a*T[-1] == b*E8[-1] for a, b in zip(E8, T))
print("The product of the squares is %s/251 times (x^2-4)(x^2-36)(x^2-100)P(x^2)." % E8[-1])
d = sum(i*c*F(10)**(i-1) for i, c in enumerate(E8) if i); v = 2*d/ev(E7, F(10)); print("Speed at s = 4:", v); assert v == F(155520, 203)
assert ev(P, 121) < 0 < ev(P, 144); print("P(121) =", ev(P, 121), " P(144) =", ev(P, 144))
lo, hi = F(11439, 1000), F(11440, 1000); assert ev(P, lo**2) < 0 < ev(P, hi**2); print("A zero with", float(lo/2-1), "< s <", float(hi/2-1))
