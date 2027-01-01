"""Tests of Theorems 1.1 to 1.5 of 'What the Exponent Measures'. No proof uses them."""
import math, os, sys
from fractions import Fraction as Fr
import numpy as np
from scipy.special import loggamma
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from spins import Spins, C, spin
rng = np.random.default_rng(5)
f = lambda s, l: np.exp(loggamma(1+l+s)-loggamma(1+l-s))

# 1. the line Re s = -1/2
worst = 0
for _ in range(20):
    m = rng.integers(0, 7)/2; l = m+np.arange(rng.integers(1, 7)); z = rng.normal(size=len(l))+1j*rng.normal(size=len(l))
    th = (np.arange(200000)+.5)/200000*math.pi-math.pi/2; tau = np.tan(th)
    M = sum(c*f(-.5+1j*tau, k) for c, k in zip(z, l))
    worst = max(worst, abs((abs(M)**2/np.cos(th)**2).sum()*math.pi/200000/(2*math.pi)-(abs(z)**2/(2*l+1)).sum()))
print('Plancherel identity, 20 random lists: largest error %.1e' % worst)

# 2. arbitrary five spins
def rows(S):
    """components g with their vectors u_{gp}, lowest p first"""
    Y, G = S.square(1, 2), S.square(0, 1, 2); w, U = np.linalg.eigh(G+math.sqrt(2)*Y)
    g = spin(np.einsum('ij,ij->j', U, G@U)); p = spin(np.einsum('ij,ij->j', U, Y@U)); out = {}
    for i in np.argsort(p): out.setdefault(g[i], []).append((p[i], U[:, i]))
    return out
cases = {0: 0, 1: 0}; worst = 0; degrees = {}; four = 0
while min(cases.values()) < 150:
    t = tuple(int(x) for x in rng.integers(1, 8, 4)); J = int(rng.integers(1, 8))
    if (sum(t)+J) % 2 or J > sum(t): continue
    S = Spins(t, J)
    if S.n == 0: continue
    cases[J % 2] += 1; X = S.square(0, 1); wX, UX = np.linalg.eigh(X); lX = spin(wX)/2
    F = lambda s: (UX*f(s, lX))@UX.T
    R = rows(S); assert len(R) <= min(t[3], J)+1
    for name, O in (('T', S.T()), ('Q', S.Q())):
        O0 = sum(np.outer(UX[:, lX == l]@(UX[:, lX == l].T@O@UX[:, lX == l])[:, j], UX[:, lX == l][:, j]) for l in set(lX) for j in range((lX == l).sum()))
        s = 0.37+0.21j; K = (1-s)*O@X+s*X@O+s*(s-1)*(O-2*O0)
        worst = max(worst, abs(F(s)@O-K@F(s-1)).max()/(1+abs(F(s)@O).max()))
        for g, ug in R.items():
            for h, uh in R.items():
                row = ug[0][1]@K@sum(np.outer(u, u) for _, u in uh)
                if abs(g-h) > 2: assert abs(row).max() < 1e-8*(1+abs(K).max()); continue
                D = min(len(uh)-1, 2+(ug[0][0]-uh[0][0])//2); assert D <= 3 or len(uh) == 1
                basis = np.array([uh[0][1]@np.linalg.matrix_power(X/(1+abs(X).max()), j) for j in range(max(D, 0)+1)]).T
                c, *_ = np.linalg.lstsq(basis.astype(complex), row, rcond=None)
                worst = max(worst, abs(basis@c-row).max()/(1+abs(K).max())); degrees[D] = degrees.get(D, 0)+1
print('recurrence for five spins: %d sets with integral J, %d with half-odd J, largest relative error %.1e, blocks by degree %s' % (cases[0], cases[1], worst, dict(sorted(degrees.items()))))
# the fourth argument is needed at both ends
for B in (2, 3, 4):
    S = Spins((2*B,)*4, 2); R = rows(S); X = S.square(0, 1); wX, UX = np.linalg.eigh(X); lX = spin(wX)/2; out = []
    for O in (S.T(), S.Q()):
        O0 = sum(np.outer(UX[:, lX == l]@(UX[:, lX == l].T@O@UX[:, lX == l])[:, j], UX[:, lX == l][:, j]) for l in set(lX) for j in range((lX == l).sum()))
        s = 0.37; K = (1-s)*O@X+s*X@O+s*(s-1)*(O-2*O0); uh = R[2*B]; row = R[2*B-2][0][1]@K@sum(np.outer(u, u) for _, u in uh)
        basis = []; v = uh[0][1].copy()
        for i in range(4): basis.append(v); v = v@(X-(s-1+i)*(s+i)*S.one)
        c, *_ = np.linalg.lstsq(np.array(basis).T.astype(complex), row, rcond=None); out.append((abs(c[0]), abs(c[3])))
    print('  B=%d: first and last of the four coefficients for T %.3g, %.3g and for Q %.3g, %.3g' % ((B,)+out[0]+out[1]))

# 3. four equal spins, J = 1, in exact arithmetic
def mul(p, q):
    r = [Fr(0)]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): r[i+j] += x*y
    return r
def add(p, q, c=1): n = max(len(p), len(q)); return [(p[i] if i < len(p) else 0)+c*(q[i] if i < len(q) else 0) for i in range(n)]
def rise(c0, c1, k):                             # (c0+c1 s)_k
    r = [Fr(1)]
    for i in range(k): r = mul(r, [Fr(c0+i), Fr(c1)])
    return r
def comp(p, c0, c1):                             # p(c0+c1 s)
    r = [Fr(0)]; q = [Fr(1)]
    for c in p: r = add(r, [c*x for x in q]); q = mul(q, [Fr(c0), Fr(c1)])
    return r
def trim(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p
ok = 0
for A in range(2, 14):
    n = A-1; mu = lambda l: Fr(2*l+1, l*(l+1)); b = lambda l: l*(A*A-l*l)
    P = [None]+[[(2*l+1)*x for x in mul(rise(1, 1, l-1), rise(l+2, -1, n-l))] for l in range(1, A)]
    Cmap = lambda p: trim(add(mul([0, A, -1], comp(p, 0, -1)), mul([1, -2, 1], comp(p, 1, -1))))
    for j in range(1, A):
        H = {l: ((b(l)*((l == j)-(l-1 == j and l > 1))-b(l+1)*((l+1 == j)-(l == j)))/(2*mu(l))) for l in range(1, A)}
        image = [Fr(0)]
        for l in range(1, A): image = add(image, [H[l]*x for x in P[l]])
        assert trim(image) == Cmap(Cmap(P[j])) and len(Cmap(P[j])) <= A-1; ok += 1
print('two reflections: the square is T^2 in all %d basis vectors for A = 2 to 13, exactly' % ok)
def turn(S):                                     # contents of a,b,c,d to b,c,d,a
    M = np.zeros((len(S.states),)*2)
    for m, i in S.index.items(): M[S.index[(m[3], m[0], m[1], m[2])], i] = 1
    return S.V.T@M@S.V
for t in range(1, 13):
    S = Spins((t,)*4, 2); w, U = np.linalg.eigh(S.T()); W = turn(S); assert abs(W-S.move(0)).max() < 1e-9
    v = [U[:, i].conj()@W@U[:, i] for i in range(S.n) if w[i] > 1e-7]; assert len(v) == t and all(abs(z-1j*(-1)**j) < 1e-7 for j, z in enumerate(v))
print('quarter turn: i, -i, i, ... on all positive levels for outer spins 1/2 to 6')

# 4. unequal spins, J = 1
def side(al, r, h, N):
    m, n, A = r+al, r-al, N+al+r+h; t, q = A-h, 2*h; l = m+np.arange(N); X = l*(l+1); k = l+.5; rho = (m*m+n*n)/2; eps = A**-2
    H = np.diag((A*al)**2+(r*h)**2+A*A/4*X/k*sum((j-rho/j if j.all() else 0)*(1+eps*(h*h-j*j)) for j in (np.where(l > 0, l, 1), l+1)))
    M = lambda j: math.sqrt(max((j*j-m*m)*(j*j-n*n)*(t*t-j*j)*((t+q)**2-j*j), 0))/(j*A*A)
    for i in range(1, N): H[i, i-1] = H[i-1, i] = -A*A/4*M(l[i])*math.sqrt(X[i]/k[i]*X[i-1]/k[i-1])
    R = np.cumprod([1]+[math.sqrt((x+m)*(x+n)*(t-x)*(t+q+x)/((x-m)*(x-n)*(t+x)*(t+q-x))) for x in l[1:]])
    poch = lambda a, j: np.prod([a+i for i in range(j)]) if j else 1.
    P = lambda u: np.sqrt((2*l+1)*X)*R*np.array([poch(u+m, i)*poch(l[i]+2-u, N-1-i) for i in range(N)])
    return dict(H=H, P=P, m=m, t=t, b=(2*m+1)*poch(1+2*r, N-1)*poch(2*m+2, N-1))
def maps(al, r, h, N):
    s, o = side(al, r, h, N), side(al, h, r, N); u = -s['m']-np.arange(N)
    Cp = np.array([(x+s['m'])*(s['t']-x)*o['P'](-r-h-x)+x*(x-1)*o['P'](1-r-h-x) for x in u])
    return math.sqrt(s['b']/o['b'])*np.linalg.solve(np.array([s['P'](x) for x in u]), Cp), s['H']
worst = [0]*3; cnt = 0
for _ in range(300):
    al, r, h = rng.uniform(.3, 3), rng.uniform(0, 3), rng.uniform(0, 3); N = int(rng.integers(1, 7))
    if rng.random() < .5: al, r, h = (round(2*v)/2 for v in (al, r, h)); al = max(al, .5)
    L, H = maps(al, r, h, N); K, G = maps(al, h, r, N); cnt += 1
    worst[0] = max(worst[0], abs(L.T-K).max()/abs(L).max()); worst[1] = max(worst[1], abs(L@K-H).max()/abs(H).max())
    w, v = np.linalg.eigh(G); w2, v2 = np.linalg.eigh(H); v = v*np.sign(v[0]); v2 = v2*np.sign(v2[0])
    worst[2] = max(worst[2], max(abs(L@v[:, j]-(-1)**j*math.sqrt(w[j])*v2[:, j]).max() for j in range(N))/math.sqrt(w[-1]))
print('unequal spins: %d parameter sets, relative errors of adjoint, product and alternating signs: %.1e, %.1e, %.1e' % (cnt, *worst))
worst = 0; cnt = 0
while cnt < 150:
    t = tuple(int(x) for x in rng.integers(1, 9, 4))
    if sum(t) % 2: continue
    a, b, c, d = (x/2 for x in t); x, y, z = a+c-b-d, a+d-b-c, a+b-c-d; A = 1+sum(t)/4; al, r, h = (abs(v)/2 for v in (x, y, z))
    N = round(A-al-r-h)
    if al == 0 or N < 1: continue
    S = Spins(t, 2); w = np.linalg.eigvalsh(S.T()); w = np.sort(w[w > 1e-6])**2; cnt += 1
    e = np.linalg.eigvalsh(side(al, r, h, N)['H'])-(A*x*y*z/4+(A*al)**2+(r*h)**2); e = e[e > 1e-6]
    assert len(e) == len(w); worst = max(worst, (abs(e-w)/w).max() if len(w) else 0)
print('the shifted square against spin matrices, %d sets of spins: largest relative error %.1e' % (cnt, worst))
