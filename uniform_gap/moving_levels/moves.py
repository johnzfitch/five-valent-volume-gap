"""Checks for "How the Levels Move When the Spins Change". Floating point. No proof uses this program."""
import math, random
from math import lgamma, exp, sqrt, pi, log
import numpy as np

def gam(t):   # Gamma(t+1)/Gamma(t+1/2), also for negative nonintegral 2t
    return math.gamma(t+1)/math.gamma(t+.5) if t < 60 else exp(lgamma(t+1)-lgamma(t+.5))
def grid(p, t, r, w, J):
    """|8T| from sources to equations; pairs (p,t) and (r,w) in any order, p+t integral."""
    a, m, b, n = p+t+1, abs(p-t), r+w+1, abs(r-w)
    S, P = {}, {}
    for l in np.arange(m, a-.5):
        for k in np.arange(n, b-.5):
            if abs(l-k) <= J+1e-9 and l+k >= J-1e-9:
                c = S if round(l+k-J) % 2 else P; c[float(l), float(k)] = len(c)
    x = lambda l: (a*a-l*l)*(l*l-m*m)/(4*l*l-1); y = lambda k: (b*b-k*k)*(k*k-n*n)/(4*k*k-1)
    B = np.zeros((len(P), len(S)))
    def link(l, k, v, z): return sqrt(max(4*v*(l+k-J)*(l+k+J+1)*z*(2*J+1-z), 0))
    for (l, k), j in S.items():
        for q, v in (((l-1, k), lambda: link(l, k, x(l), J+l-k)), ((l, k-1), lambda: link(l, k, y(k), J-l+k)),
                     ((l+1, k), lambda: link(l+1, k, x(l+1), J+l+1-k)), ((l, k+1), lambda: link(l, k+1, y(k+1), J-l+k+1))):
            if q in P: B[P[q], j] = v()
    return B
def levels(*o):
    B = grid(*o)
    if not B.size: return np.array([])
    s = np.linalg.svd(B, compute_uv=False); return np.sort(s[s > 1e-9*max(1, s[0])])
def lev(A, B, C, D, J):      # any order, choose a first pair with integral sum
    o = [A, B, C, D]
    for i in (1, 2, 3):
        if (o[0]+o[i]) % 1 == 0:
            r = [o[j] for j in (1, 2, 3) if j != i]; return levels(o[0], o[i], *r, J)
    return levels(o[1], o[2], o[0], o[3], J) if (o[1]+o[2]) % 1 == 0 else levels(o[1], o[3], o[0], o[2], J)

# 1. one level in two pairings, and the first reversal
print("1. (18,18,47/2,47/2;35): %.5f, all four lowered by 1/2: %.5f" % (levels(18, 18, 23.5, 23.5, 35)[0], levels(17.5, 17.5, 23, 23, 35)[0]))

# 2. the congruence of Lemma 4.1 on random lists and on the chains
rng = np.random.default_rng(1); err = 0
def maps(a, b, pp, qq):
    idx = {(i, j): i*(qq+1)+j for i in range(pp+1) for j in range(qq+1)}; n = len(idx)
    c, s, e, t = np.sqrt(a), np.sqrt(1-a), np.sqrt(b), np.sqrt(1-b)
    Z0, Z1, L, N = (np.zeros((n, n)) for _ in range(4)); v, w = np.zeros(n), np.zeros(n)
    for (i, j), k in idx.items():
        v[k] = a[i]+b[j+1]-1; w[k] = a[i+1]+b[j]-1
        if (i+1, j) in idx: q = idx[i+1, j]; Z0[k, q] = Z0[q, k] = s[i+1]*c[i]; Z1[k, q] = Z1[q, k] = s[i+1]*c[i+2]
        if (i, j+1) in idx: q = idx[i, j+1]; Z0[k, q] = Z0[q, k] = -t[j+1]*e[j+2]; Z1[k, q] = Z1[q, k] = -t[j+1]*e[j]
        L[k, k] = c[i]*e[j+1]; N[k, k] = c[i+1]*e[j]
        if (i-1, j+1) in idx: L[k, idx[i-1, j+1]] = -s[i]*t[j+1]
        if (i+1, j-1) in idx: N[k, idx[i+1, j-1]] = -s[i+1]*t[j]
    return idx, Z0, Z1, L, N, v, w
for _ in range(20):
    pp, qq = rng.integers(1, 6, 2); a = rng.uniform(.6, 1, pp+2); b = rng.uniform(.6, 1, qq+2); a[0] = a[-1] = b[0] = b[-1] = 1
    idx, Z0, Z1, L, N, v, w = maps(a, b, pp, qq); Q = N@np.linalg.inv(L)
    F0 = rng.uniform(1, 2, len(v)); F1 = F0.copy()
    for (i, j), k in idx.items():
        if (i+1, j-1) in idx: F1[k] = F0[idx[i+1, j-1]]
    err = max(err, abs(Z1-Q@Z0@Q.T).max(), abs(Q.T@np.diag(1/w)@Q-np.diag(1/v)).max(), abs(N.T@np.diag(F1)@N-L.T@np.diag(F0)@L-np.diag(w*F1-v*F0)).max())
print("2. Lemma 4.1 on random lists: largest error %.0e" % err)

# 3. the theorem on two equal spins, and the scalar test
random.seed(2); n = bad = 0; least = 9; neg = 0
while n < 3000:
    A = random.randint(1, 16)/2; B = A+random.randint(0, 10)/2; C = B+random.randint(0, 20)/2; J = random.randint(1, int(2*(A+B)))/2
    if (2*(A+B+2*C+J)) % 2 or 2*C < A+B+J or 12*C+18 < 14*B: continue
    q, r = lev(A, B, C, C, J), lev(A, B, C+1, C+1, J)
    if not len(q): continue
    assert len(q) == len(r); n += 1; bad += (r <= q).any(); least = min(least, (r/q).min())
print("3. Theorem 1.2: %d random steps, %d exceptions, least quotient %.4f" % (n, bad, least))

# 4. the conjecture: two spins C, D with C+D >= A+B+J
random.seed(7); n = bad = 0; least = expo = 9
while n < 6000:
    top = random.choice((6, 12, 24)); A, B = random.randint(1, top)/2, random.randint(1, top)/2; C, D = random.randint(1, 2*top)/2, random.randint(1, 2*top)/2
    if C+D < A+B+.5: continue
    J = random.randint(1, int(2*min(C+D-A-B, A+B+C+D)))/2
    if (2*(A+B+C+D+J)) % 2: continue
    q, r = lev(A, B, C, D, J), lev(A, B, C+1, D+1, J)
    if not len(q): continue
    assert len(q) == len(r); n += 1; bad += (r <= q*(1+1e-10)).any(); least = min(least, (r/q).min()); expo = min(expo, log(r[0]/q[0])/log((C+D+3)/(C+D+1)))
print("4. The conjecture: %d random steps, %d exceptions, least quotient %.4f, least exponent of the least level %.3f" % (n, bad, least, expo))
def deriv(A, B, n, J, M):
    """The saturated grid with real M: H and its derivative, and the diagonal G of Theorem 1.3."""
    a, m = A+B+1, abs(A-B); s = {}
    for l in np.arange(m, a-.5):
        for k in np.arange(n, l+J+.1):
            if abs(l-k) <= J+1e-9 and l+k >= J-1e-9: s[float(l), float(k)] = len(s)
    X = np.zeros((len(s),)*2); Y = X.copy(); g = {}; val = .5
    for k in np.arange(n, a+J+.1):
        if k > n: val = M*M/(M*M-k*k)-val
        g[float(k)] = val
    for (l, k), i in s.items():
        if (l-1, k) in s: X[i, s[l-1, k]] = X[s[l-1, k], i] = sqrt(4*(a*a-l*l)*(l*l-m*m)/(4*l*l-1)*(l+k-J)*(l+k+J+1)*(J+l-k)*(J+1-l+k))
        if (l, k-1) in s: Y[i, s[l, k-1]] = Y[s[l, k-1], i] = sqrt(4*(M*M-k*k)*(k*k-n*n)/(4*k*k-1)*(l+k-J)*(l+k+J+1)*(J-l+k)*(J+1+l-k))
    return X, Y, np.array([g[k] for l, k in s])
random.seed(5); e = 0; cnt = pos = 0; low = 9
while cnt < 1500:
    A, B = random.randint(1, 10)/2, random.randint(1, 10)/2; J = random.randint(1, int(2*(A+B)))/2; n = random.randint(0, 12)/2
    if (A+B) % 1 or (n+J) % 1: continue
    K = A+B+J; M = K+1+random.random()*random.choice((.1, 2, 20))
    X, Y, g = deriv(A, B, n, J, M)
    if len(X) < 2: continue
    H = X+Y; t = 1e-5*M; Hp = (deriv(A, B, n, J, M+t)[1]-deriv(A, B, n, J, M-t)[1])/(2*t)
    e = max(e, abs(M*Hp-g[:, None]*Y-Y*g).max()/max(1, abs(Y).max())); assert g.min() >= .5-1e-12
    w, V = np.linalg.eigh(H); cut = 1e-8*max(1, w[-1]); idx = [i for i in range(len(w)) if w[i] > cut]
    if not idx: continue
    i = idx[0]; cnt += 1
    if len(idx) > 1 and w[idx[1]]-w[i] < 1e-6*w[-1]: continue
    d = 2*(V[:, i]*g)@((w[i]*np.eye(len(w))-X)@V[:, i])/w[i]; low = min(low, d); pos += d > 0
print("   the identity (5.2): error %.0e. Logarithmic derivative of the least level: least value %.3f in %d cases" % (e, low, cnt))

# 5. the matrix between the spins
def between(A, B, C, M, s):
    """The matrix (6.1), M stands for kappa; returns it with the labels."""
    D = s/2-M; J = s/2; a, m, b, d = B+C+1, C-B, A+D+1, D-A; site = {}
    for l in np.arange(m, B+C+.1):
        for g in np.arange(-A-M, A-M+.1):
            if l+g > -.5 and l-g > -.5: site[float(l), float(g)] = len(site)
    H = np.zeros((len(site),)*2, complex)
    for (l, g), i in site.items():
        for q, v, r0, n0 in (((l-1, g), (a*a-l*l)*(l*l-m*m)/(4*l*l-1) if l > m else 0, l+g-1, l-g-1), ((l, g-1), (b*b-(J+g)**2)*((J+g)**2-d*d)/(4*(J+g)**2-1) if g > -A-M else 0, l+g-1, l-g)):
            if q in site: H[i, site[q]] = H[site[q], i] = 2*np.sqrt(complex(v*(r0+1)*(n0+1)*(s+r0+2)*(s-n0)))
    return H, site
worst = axes = 0; cnt = 0; kk = {}
for A, B, C, M in ((1, 1.5, 2.5, .5), (1.5, 2, 2, -.5), (2, 2, 2, 0), (1, 2, 3, 0), (1.5, 3, 4, .5), (2, 2.5, 3.5, 0), (1, 2.5, 2.5, -1)):
    if (A+B+C+M) % 1: M += .5
    for s in np.arange(max(1, 2*(A+M)), 2*(A+M)+9) if 2*(A+M) >= 1 else np.arange(1, 9):
        s = round(s)
        if s/2-M < A: continue
        ev = np.linalg.eigvals(between(A, B, C, M, s+.37)[0]); axes = max(axes, np.minimum(abs(ev.real), abs(ev.imag)).max()/max(1, abs(ev).max()))
        H, site = between(A, B, C, M, s); ins = [i for (l, g), i in site.items() if l-g <= s+.1]; out = [i for (l, g), i in site.items() if l-g > s+.1]
        if not out or not ins: continue
        L = H[np.ix_(ins, ins)].real; R = H[np.ix_(out, out)].imag; V = np.zeros((len(ins), len(out))); d = 1e-7
        Hd = between(A, B, C, M, s+d)[0]; V = Hd[np.ix_(ins, out)].real/sqrt(d)
        nul = lambda X: (lambda w, U: U[:, abs(w) < 1e-8*max(1, abs(w).max())])(*np.linalg.eigh(X))
        KL, KR = nul(L), nul(R); nu = np.linalg.svd(KL.T@V@KR, compute_uv=False) if KL.shape[1] and KR.shape[1] else np.array([])
        nu = np.sort(nu[nu > 1e-4]); gen = np.linalg.matrix_rank(between(A, B, C, M, s+.37)[0], tol=1e-7*abs(H).max()); h = len(site)-gen
        assert 2*len(nu) == KL.shape[1]+KR.shape[1]-h, (A, B, C, M, s, len(nu), KL.shape[1], KR.shape[1], h)
        d = 1e-6; ev = np.sort(np.linalg.eigvals(between(A, B, C, M, s+d)[0]).real); small = [x for x in ev if 1e-3*sqrt(d) < x and x < 50*sqrt(d)*max([1, *nu])][:len(nu)]
        for x, y in zip(small, nu): worst = max(worst, abs(x/sqrt(d)/y-1)); cnt += 1
print("5. Theorem 1.6: distance of the eigenvalues from the axes %.0e, %d crossings, largest error of the speeds at distance 1e-6: %.0e" % (axes, cnt, worst))
bad = tot = 0; sharp = 9
for A, B, C in ((1, 1.5, 2.5), (1, 2.5, 2.5), (2, 2.5, 3.5), (1.5, 2, 2), (1.5, 3, 4), (2, 3.5, 4.5), (2.5, 4, 4)):
    for M in np.arange(-A-B-C, A+B+C+.1):
        for N in range(3, 24, 2):
            J = N/2; D = J-M
            if D < A or D < .5: continue
            H, site = between(A, B, C, M, N); ins = [i for (l, g), i in site.items() if l-g <= N+.1]; out = [(l, g) for (l, g) in site if l-g > N+.1]
            if len(ins) < 2: continue
            q = np.linalg.eigvalsh(H[np.ix_(ins, ins)].real); q = q[q > 1e-8*max(1, abs(q).max())]
            thr = 2*sqrt(2*(N+1)/pi*(N+.5)); ev = sum(round(l-g) % 2 == 0 for l, g in out); od = len(out)-ev
            zero = len(ins)-2*len(q); odd_in = sum(round(l-g) % 2 == 1 for (l, g) in site if l-g <= N+.1); k = odd_in-len(q)
            tot += 1; bad += (q < thr-1e-9).sum() > ev-od-k
            if ev-od == k and len(q): sharp = min(sharp, q[0]/thr)
print("   Theorem 1.7: %d vertices, the count fails %d times. Without unused zeros the least q is %.3f times the bound or larger" % (tot, bad, sharp))
ev = lambda s: np.linalg.eigvals(between(2, 2, 2, 0, s)[0])
cr = [s for s in np.arange(4.02, 5, .02) if (abs(ev(s).real) > 1e-3).sum() != (abs(ev(s+.02).real) > 1e-3).sum()]
d = 1e-6; x = np.sort(ev(4+d).real); x = x[x > 1e-5][0]
print("   spins (2,2,2), kappa = 0: speed at s = 4: %.3f (155520/203 = %.3f); a further change of the number of real levels near s = %s" % (x*x/d, 155520/203, [round(float(c)+.01, 2) for c in cr]))
