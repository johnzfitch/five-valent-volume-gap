"""Checks for "The Sharp Gap with a Repeated Outer Spin". Floating point and fractions. No proof uses this program."""
import math, itertools, random
from fractions import Fraction as F
from math import comb, lgamma, pi, sqrt, exp, log
import numpy as np

def gam(t): return exp(lgamma(t+1)-lgamma(t+.5))
def links(p, t):
    lab = np.arange(t-p, t+p+.25)
    return lab, {float(l): sqrt(max(((p+t+1)**2-l*l)*(l*l-(t-p)**2)/(4*l*l-1), 0)) if l > t-p else 0. for l in lab}
def region(p, t, p2, t2, J, sign=1):
    """Z from the sources to the equations, the weights, and the sites. Pairs (p,t) and (p2,t2), p<=t, p2<=t2."""
    L, x = links(p, t); K, y = links(p2, t2)
    S, P = {}, {}
    for l in L:
        for k in K:
            if abs(l-k) <= J+1e-9 and l+k >= J-1e-9:
                c = S if round(l+k-J) % 2 else P
                c[float(l), float(k)] = len(c)
    Z = np.zeros((len(P), len(S)))
    for (l, k), i in P.items():
        for q, v in (((l-1, k), x[l]), ((l+1, k), x.get(l+1, 0.)), ((l, k-1), sign*y[k]), ((l, k+1), sign*y.get(k+1, 0.))):
            if q in S: Z[i, S[q]] = v
    D2 = lambda l, k: 4*gam((l+k-J)/2)*gam((l+k+J+1)/2)*gam((J+l-k)/2)*gam((J-l+k)/2)
    return Z, np.array([D2(*s) for s in P]), np.array([D2(*s) for s in S]), P, S
def levels(a, b, c, d, J):
    p = sorted((a, b)); r = sorted((c, d))
    Z, dp, ds, P, S = region(*p, *r, J)
    if not len(dp) or not len(ds): return np.array([])
    s = np.linalg.svd(np.sqrt(dp)[:, None]*Z*np.sqrt(ds), compute_uv=False)
    return np.sort(2*s[s > 1e-9*max(1, s[0])])

# ---- the cost of one chain, Lemma 3.1
def G(B, C, y):
    lab, x = links(B, C); x = [x[float(l)] for l in lab]; N = len(lab); M = np.zeros((N, N))
    for j in range(N-1):
        f = np.zeros(N); f[j] = 1; u = np.zeros(N)
        for i in range(N-1): u[i+1] = (f[i]+y*u[i]-(x[i]*u[i-1] if i else 0))/x[i+1]
        M[:, j] = u
    return M
def frob(B, C, y):
    n = int(2*B); m = int(round(C-B)) if (C-B) % 1 == 0 else None
    h = [(-1)**i*comb(n, i) for i in range(n+1)]
    D = lambda s, v: math.gamma(s+1+v)*math.gamma(s+1-v)
    t = [1/D(C, i-B) for i in range(n+1)]
    p = [abs(a)/b for a, b in zip(h, t)]; w = [abs(a)*b for a, b in zip(h, t)]; s = [2*(i-B)-y for i in range(n+1)]
    z = [i for i in range(n+1) if abs(s[i]) < 1e-12]
    if z:
        j = z[0]; return sum((p[j]*w[i]+p[i]*w[j]-2*h[i]*h[j])/(4*(i-j)**2*h[j]**2) for i in range(n+1) if i != j)
    a = lambda v: sum(q/r**2 for q, r in zip(v, s))
    return (a(p)*a(w)-a(h)**2)/sum(q/r for q, r in zip(h, s))**2
err = 0; big = 0
for B in np.arange(.5, 8.1, .5):
    for C in np.arange(B, B+6.1, .5):
        for y in (0, 1, 2, 3, 1.5):
            g = np.linalg.norm(G(B, C, y))**2; err = max(err, abs(g/frob(B, C, y)-1))
            if y == 1: big = max(big, g)
print("Lemma 3.1: largest relative error of the formulas %.0e. Largest norm of G(1)^2 here %.4f, pi^2/4 = %.4f" % (err, big, pi**2/4))
print("           norm of G(1)^2 at B = C = 50.5: %.4f" % frob(50.5, 50.5, 1))

# ---- Theorem 4: line for a short spin
best = (9,)
for B in np.arange(.5, 5.1, .5):
    for C in np.arange(B, 7.1, .5):
        for D in list(np.arange(C, 12.1, .5))+[40, 40.5]:
            for J in np.arange(.5, D+B+C+.6, .5):
                if (2*(.5+B+C+D+J)) % 2 or (J > D+20): continue
                if (C-B) % 1: q = levels(.5, D, B, C, J) if (.5+D) % 1 == 0 else None
                else: q = levels(B, C, .5, D, J)
                if q is not None and len(q): best = min(best, (q[0]/J, B, C, D, J))
c = 4*sqrt(10-6*sqrt(2))
print("Theorem 1.2: least q/J here %.6f at (1/2,%g,%g,%g), J = %g. The constant is %.6f" % (*best, c))
print("           q/J for (1/2,1,1,D), J = D+1/2:", ", ".join("D = %d: %.5f" % (D, levels(1, 1, .5, D, D+.5)[0]/(D+.5)) for D in (10, 100, 1000)))

# ---- Theorem 5.2 and the second bound
random.seed(3); bad = 0; n = 0; tight = 0
while n < 1500:
    A, B, C = sorted(random.randint(2, 16)/2 for _ in range(3)); D = random.randint(int(2*A), 24)/2; J = random.randint(3, 30)/2
    if (C-B) % 1 or (2*(A+B+C+D+J)) % 2: continue
    s = sorted((A, B, C, D))
    if J % 1 == 0:
        if len(set(s)) < 4 or len({x % 1 for x in s}) > 1: continue
        A, B, C, D = s
    else:
        cong = [x for x in s if sum((x-y) % 1 == 0 for y in s) == 3]; t = [x for x in s if x not in cong]
        if len(cong) != 3: continue
        p, B, C = cong; t = t[0]; A, D = min(p, t), max(p, t)
    Z, dp, ds, P, S = region(B, C, A, D, J)
    if not len(dp) or not len(ds): continue
    q = levels(B, C, A, D, J)
    if not len(q): continue
    mu = dp.min()*ds.min(); Fm = max(frob(B, C, 2*v) for v in np.arange(-A, A+.1))
    rank = sum(l > C-B for l, k in S)
    assert rank == len(q), (A, B, C, D, J)
    n += 1; bad += q[0] < 2*sqrt(mu/Fm)*(1-1e-9); tight = max(tight, 2*sqrt(mu/Fm)/q[0])
    assert mu >= (4 if J % 1 == 0 else 8/pi)*J*(J+1)*(1-1e-12)
print("Theorem 5.2 and Lemma 5.1: %d vertices, the bound fails %d times, largest quotient bound/q %.3f" % (n, bad, tight))

# ---- Lemma 6.5: projections
import functools
def cg0(l, k, j):
    g = l+k+j
    if g % 2 or abs(l-k) > j or j > l+k: return F(0)
    g //= 2; return F(comb(2*g-2*l, g-l)*comb(2*g-2*k, g-k)*comb(2*g-2*j, g-j), (2*g+1)*comb(2*g, g))
e = 0
for l, k, j in itertools.product(range(0, 9), repeat=3):
    v = float(cg0(l, k, j))
    if v: e = max(e, abs(v*pi/2*4*gam((l+k-j)/2)*gam((l+k+j+1)/2)*gam((j+l-k)/2)*gam((j-l+k)/2)-1))
x = np.polynomial.legendre
e2 = max(abs(float(cg0(l, k, j))-.5*np.dot(x.leggauss(20)[1], x.legval(x.leggauss(20)[0], [0]*l+[1])*x.legval(x.leggauss(20)[0], [0]*k+[1])*x.legval(x.leggauss(20)[0], [0]*j+[1]))) for l, k, j in itertools.product(range(7), repeat=3))
def eig(p, t):
    lab, d = links(p, t); X = np.diag([d[float(l)] for l in lab[1:]], 1); w, V = np.linalg.eigh(X+X.T); return lab, V*np.sign(V[0])
worst = [0, 0]
for A, B, D in ((2, 4, 9), (3, 4, 8), (1.5, 3.5, 7.5), (4, 7, 12), (1, 6, 10)):
    C = B+3; lx, U = eig(B, C); ly, V = eig(A, D)
    for J in range(1, int(2*B+3+A+D), 2):
        Z, dp, ds, P, S = region(B, C, A, D, J)
        for iv, v in enumerate(np.arange(-A, A+.1)):
            iu = int(round(v+B)); L = 2*D+1
            val = sum((U[int(l-3), iu]*V[int(k-(D-A)), iv])**2/ds[i] for (l, k), i in S.items())
            worst[1] = max(worst[1], val*2*max(L, 4*abs(v)+1)/pi)
            T = np.zeros((len(lx), len(lx)))
            for (l, k), i in P.items(): T[int(l-3), int(l-3)] += V[int(k-(D-A)), iv]**2/dp[i]
            worst[0] = max(worst[0], np.linalg.eigvalsh(U.T@T@U)[-1]*2*L/pi)
print("Lemma 6.5: errors of the two formulas for the coefficients %.0e, %.0e. Largest quotients of the two bounds %.3f, %.3f" % (e, e2, *worst))

# ---- Sections 8 to 10: repeated spins
def W_old(M, N, n, h, l, k):
    H = h+.5; X = lambda l: (M*M-l*l)*l*l/(4*l*l-1) if l else 0.; Y = lambda k: (N*N-k*k)*(k*k-n*n)/(4*k*k-1) if k > n else 0.
    return 2*(k+H)*(X(l)-X(l+1))-2*l*(Y(k)-Y(k+1)), X, Y
def form(P_, A, B, J, new):
    """Least eigenvalue of Re<Z psi, U psi> minus the sum of weights, and the least singular data."""
    M, N, n, h = 2*P_+1, A+B+1, B-A, J+.5; H = J+1
    Z, dp, ds, P, S = region(P_, P_, A, B, J, sign=-1)
    U = np.zeros_like(Z); th = .5 if N > M else 0.
    for (l, k), i in P.items():
        u, d = l+k, l-k; al, be = u+J+1, H-d
        if new: j = (J-d-1)/2; al -= 2/(j+2)-2/(h+1); be -= 2*th*(j+1)/(j+2)
        for q, dd, du in (((l-1, k), -1, -1), ((l+1, k), 1, 1), ((l, k-1), 1, -1), ((l, k+1), -1, 1)):
            if q in S: U[i, S[q]] = Z[i, S[q]]*(al*dd+be*du)
    w = np.zeros(len(S))
    for (l, k), i in S.items():
        W, X, Y = W_old(M, N, n, h, l, k)
        if new:
            ii = (l+k-J-1)/2; j = (J-l+k)/2; eta = 2/((j+1)*(j+2)); t = 2/(j+1)-2/(h+1); s = 2*th*j/(j+1)
            W += -(t+s)*(X(l)-X(l+1))+(t-s)*(Y(k)-Y(k+1))+eta*((1/(2*ii+1)-th)*X(l)+(th-1/(2*ii+2))*Y(k+1))
        w[i] = W
    Q = (Z.T@U+U.T@Z)/2-np.diag(w)
    return np.linalg.eigvalsh(Q)[0]/max(1, abs(w).max()), w, ds, dp, Z, P, S
random.seed(4); low = [0, 0]; cnt = 0
while cnt < 400:
    P_ = random.randint(2, 20)/2; A = random.randint(2, 20)/2; n = random.choice((.5, .5, 1.5, 2.5, 4.5)); J = random.randint(2, 9)+.5
    M, N = 2*P_+1, 2*A+n+1
    if (4*P_+4*A+2*n+2*J) % 2 or J > 2*P_+2*A+n: continue
    low[0] = min(low[0], form(P_, A, A+n, J, False)[0])
    if n == .5: low[1] = min(low[1], form(P_, A, A+n, J, True)[0])
    cnt += 1
print("Lemma 2.2 and Lemma 10.1: least relative eigenvalue of the form minus the weights %.0e, %.0e" % tuple(low))
worst = 0
for _ in range(300):
    P_ = random.randint(6, 40)/2; J = random.randint(2, 8)+.5; A = random.randint(2, 10)/2; n = random.choice((.5, 1.5, 2.5))
    if 2*P_+1 < 2*A+n+1+J or (4*P_+4*A+2*n+2*J) % 2: continue
    M = 2*P_+1; Z, dp, ds, P, S = region(P_, P_, A, A+n, J)
    if not len(ds): continue
    I = {}; T = {}
    for (l, k), i in P.items(): I[l] = max(I.get(l, 0), 1/dp[i])
    for (l, k), i in S.items(): T[l] = T.get(l, 0)+2*(l+J-k)/ds[i]
    xx = lambda l: (M*M-l*l)*l*l/(4*l*l-1)
    price = sum(T[l]*sum(I.get(float(i), 0) for i in range(int(l)))/xx(l) for l in T)
    s = np.linalg.svd(np.sqrt(dp)[:, None]*Z*np.sqrt(ds), compute_uv=False)[-1]
    worst = max(worst, 1/(s*s*price))
print("Section 8: largest quotient of the true cost and the bound (8.8): %.3f" % worst)

# ---- Section 12: the further range, the large forward solution, the three sources
bad = n = 0
for A in (1, 1.5, 2.5, 4):
    for D in np.arange(A+.5, A+4.6):
        for B in np.arange(D, D+3.1):
            for C in np.arange(B, B+3.1):
                for J in np.arange(1.5, 20):
                    r = B+C-(D-A)-J-1
                    if (2*(A+B+C+D+J)) % 2 or not 0 <= r <= min(2*A, 5): continue
                    q = levels(B, C, A, D, J)
                    if not len(q): continue
                    Z, dp, ds, P, S = region(B, C, A, D, J); mu = dp.min()*ds.min()
                    hs = lambda s, x: exp(2*lgamma(s+1)-lgamma(s+1+x)-lgamma(s+1-x))
                    deg = [i for i in range(int(r)+1) if (i-r) % 2 == 0]; gb = np.arange(-B, B+.1); ga = np.arange(-A, A+.1)
                    N1 = np.array([[sum(hs(B, x)*hs(C, x)*x**(i+j) for x in gb) for i in deg] for j in deg])
                    N2 = np.array([[sum(hs(B, x)**2*hs(A, x)/hs(D, x)*x**(i+j) for x in ga) for i in deg] for j in deg])
                    w, V = np.linalg.eigh(N2)
                    if w[0] < 1e-9*w[-1]: continue
                    R = V/np.sqrt(w); K = np.linalg.eigvalsh(R.T@N1@R)[-1]
                    n += 1; bad += 2/q[0] > (1+pi/2*sqrt(K))/sqrt(mu)*(1+1e-9)
print("Theorem 12.1: %d vertices, the bound fails %d times" % (n, bad))
B = 64; J = B+.5
Z, dp, ds, P, S = region(B, B, B, B+.5, J, sign=-1); pred = np.zeros((len(S), len(S))); rest = np.zeros((len(S), len(P)))
order = sorted(S, key=lambda s: s)
L, x = links(B, B); K, y = links(B, B+.5); sol = {}
ly = np.array(K); Y = np.diag([y[float(k)] for k in ly[1:]], 1); Y = Y+Y.T; w, V = np.linalg.eigh(Y); phi = np.abs(V[:, -1])
f = phi.copy(); f[1::2] = 0; prev = np.zeros(len(ly)); cur = np.zeros(len(ly)); tot = 0.
for l in range(0, 2*B):
    nxt = (Y@cur-(x[float(l)]*prev if l else 0)+(f if l == B else 0))/x[float(l+1)]
    prev, cur = cur, nxt; ok = np.abs(l+1-ly) <= J; tot += (cur[ok]**2).sum()
print("Proposition 12.2 at B = 64: norm in the region %.2e, lower bound %.2e" % (sqrt(tot), (13/12)**(B//8-1)/(B*(2*B+2))))
def three(B):
    J = 6.5; h = 7; p = (B, B+4, B-1, B+5.5); M, N = 2*B+5, 2*B+5.5
    Z, dp, ds, P, S = region(*p, J, sign=-1); U = np.zeros_like(Z)
    for (l, k), i in P.items():
        u, d = l+k, l-k; j = (J-d-1)/2; al = u+J+1-(2/(j+2)-2/(h+1)); be = J+1-d-(j+1)/(j+2)
        for q, dd, du in (((l-1, k), -1, -1), ((l+1, k), 1, 1), ((l, k-1), 1, -1), ((l, k+1), -1, 1)):
            if q in S: U[i, S[q]] = Z[i, S[q]]*(al*dd+be*du)
    Q = (Z.T@U+U.T@Z)/2; idx = [S[5., k] for k in (6.5, 8.5, 10.5)]; s = np.linalg.svd(Z, compute_uv=False)
    R = np.sqrt(dp)[:, None]*Z*np.sqrt(ds); u, sv, vt = np.linalg.svd(R); r = int((sv > 1e-9*sv[0]).sum()); v = vt[r-1]
    low = (np.sqrt(ds)*v)@Q@(np.sqrt(ds)*v)
    return Q[np.ix_(idx, idx)]/M**2, len(ds)-r, (v[idx]**2).sum(), low
q, ker, wt, low = three(40)
print("Section 12.2: kernel of dimension %d, diagonal %s, limits %s, off the diagonal %.0e" % (ker, np.round(np.diag(q), 4), np.round([-17825/27456, -383209/320320, -491889/320320], 4), np.abs(q-np.diag(np.diag(q))).max()))
print("              weight of the least state on these sites %.4f, value of the form on it %.0f" % (wt, low))

# ---- the numbers in Section 12.3
print("Least q for outer spins P, P, A, B with 1 <= A <= B <= 9 and half-odd J >= 5/2:")
for P_ in np.arange(1, 7.1, .5):
    b = min((levels(P_, P_, A, B, J)[0], A, B, J) for A in np.arange(1, 9.1, .5) for B in np.arange(A, 9.1, .5) if (A+B) % 1 for J in np.arange(2.5, 2*P_+A+B+.1) if len(levels(P_, P_, A, B, J)))
    print("  P = %g: q = %.3f at A = %g, B = %g, J = %g" % (P_, *b))
print("Outer spins P-1/2, P, P, P and J = 5/2:")
for P_ in (1.5, 4, 16, 64, 256, 1024):
    q = levels(P_, P_, P_-.5, P_, 2.5)[0]; print("  P = %g: q = %.3f, q log(2P+1)/(2P+1) = %.3f" % (P_, q, q*np.log(2*P_+1)/(2*P_+1)))
print("Outer spins P, P, 1/2, D, half-odd J from 5/2 to 15/2, D <= P+9: least q")
for P_ in (1, 4, 16, 64):
    print("  P = %g: q = %.3f" % (P_, min(q[0] for D in np.arange(.5, P_+9.1, .5) for J in np.arange(2.5, 7.6) if (P_+P_+.5+D+J) % 1 == 0 and J <= 2*P_+.5+D for q in [levels(P_, P_, *sorted((.5, D)), J) if (D+.5) % 1 else []] if len(q))))

n = 0; best = (9e9,)
for a in range(15, 19):
    for e in range(1, 9):
        for f_ in range(e+1, 10):
            for g_ in range(f_+1, 11):
                for j in range(5, 21):
                    o = [x/2 for x in (a, a+e, a+f_, a+g_)]
                    if (sum(o)+j/2) % 1: continue
                    q = levels(o[0], o[1], o[2], o[3], j/2) if (o[0]+o[1]) % 1 == 0 else levels(o[0], o[2], o[1], o[3], j/2) if (o[0]+o[2]) % 1 == 0 else levels(o[1], o[2], o[0], o[3], j/2)
                    n += 1
                    if len(q): best = min(best, (q[0], *o, j/2))
print("Four different outer spins with 15/2 <= s1 <= 9, s4 <= s1+5, 5/2 <= J <= 10: %d vertices, least q = %.3f at" % (n, best[0]), *best[1:])
