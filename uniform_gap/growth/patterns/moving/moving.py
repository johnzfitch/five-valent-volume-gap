"""Tests of 'Moving One Spin Around the Other Three'. No proof uses them.

The operators come from spin matrices (../measure/spins.py for the charges and the exchanges, and a
second set below for the spinors of the common spin), not from the formulas of the paper."""
import itertools, math, os, sys
import numpy as np
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(here, '..', 'measure'))
from spins import Spins, C, spin
rng = np.random.default_rng(3)
half = lambda t: [x/2 for x in t]
def imbalances(t): a, b, c, d = half(t); return a+c-b-d, a+d-b-c, a+b-c-d
def chis(t): a, b, c, d = map(C, t); return (a+c-b-d)/2, (a+d-b-c)/2, (a+b-c-d)/2
def draw(top, J, n=1):
    while True:
        t = tuple(int(x) for x in rng.integers(n, top+1, 4))
        if sum(t) % 2 == 2*J % 2 and sum(t) >= 2*J:
            S = Spins(t, int(2*J))
            if S.n: return t, S

def exact_phase(sets=300):
    worst = lines = empty = 0
    for _ in range(sets):
        t, S = draw(8, 1, 0); x, y, z = imbalances(t); A = 1+sum(t)/4; N = round(A-(abs(x)+abs(y)+abs(z))/2)
        eta = int(sum(v == 0 for v in (x, y, z)) >= 2); w, U = np.linalg.eigh(S.T()); W = S.move(0); pos = [i for i in range(S.n) if w[i] > 1e-7]
        assert len(pos) == max(N-eta, 0) if N > 0 else not pos, (t, len(pos), N, eta); empty += not pos
        for j, i in enumerate(pos, 1):
            th = w[i]; om = (-1)**(j+eta+N+t[0])*np.prod([(c+1j*th)/math.hypot(c, th) for c in chis(t)])
            worst = max(worst, abs(U[:, i].conj()@W@U[:, i]-om)); lines += 1
    print('Theorem 1.1: %d sets of spins (%d without a positive level), %d levels, largest error %.1e' % (sets, empty, lines, worst))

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

def recoupling(sets=150):
    worst = 0; k = 0
    while k < sets:
        t, S = draw(10, 0); x, y, z = imbalances(t)
        if x == 0: continue
        N = S.n; X, Y = S.square(0, 1), S.square(1, 2); wX, UX = np.linalg.eigh(X); wY, UY = np.linalg.eigh(Y)
        def signs(U, M):                         # make the links of M negative
            for i in range(1, N):
                if U[:, i-1]@M@U[:, i] > 0: U[:, i] *= -1
            return U
        UX, UY = signs(UX, Y), signs(UY, X); UY = UY*np.sign(UY[:, 0]@UX[:, 0])
        B = np.diag(np.sqrt(np.maximum(wY, 0)))@UY.T@UX@np.diag(np.sqrt(np.maximum(wX, 0)))
        L, _ = maps(abs(x)/2, abs(z)/2, abs(y)/2, N); worst = max(worst, abs(L-B).max()/abs(B).max()); k += 1
    print('Proposition 3.4, the reflections as changes of the pairing: %d sets of spins, largest relative error %.1e' % (sets, worst))

def minor(J, u, rho, t):                         # H_J(u,rho)
    Ca, Cb, Cc, Cd = map(C, t); P = np.polynomial.polynomial; CJ = J*(J+1); M = np.zeros((J, J), complex)
    shift = lambda j, e: np.array([math.comb(j, k)*e**(j-k) for k in range(j+1)], complex)
    quad = lambda x, y, e: P.polymul([-x, e, 1], [-y, e, 1])
    for j in range(J):
        s = np.zeros(j+1, complex); s[j] = 1
        f = P.polyadd(P.polymul(quad(Ca, Cb, -1), shift(j, -1)), P.polymul(quad(Cc, Cd, 1), shift(j, 1)))
        f = P.polyadd(f, -P.polymul([2*rho, -2*u, CJ-Ca-Cb-Cc-Cd, 0, 2], s)); M[:, j] = np.concatenate([f, np.zeros(J+2)])[1:J+1]
    return np.linalg.det(M)/2.0**J
def joint(S):                                    # common eigenvectors of T and Q with their readings
    T, Q = S.T(), S.Q(); _, U = np.linalg.eigh(T/max(1, abs(T).max())+0.6180339*Q/max(1, abs(Q).max()))
    return U, np.einsum('ij,ij->j', U.conj(), T@U).real, np.einsum('ij,ij->j', U.conj(), Q@U).real
def determinant(top=9, sets=150):
    for J in range(1, top+1):
        worst = 0; lines = 0; most = 0; vals = []
        for _ in range(sets):
            t, S = draw(8, J); U, th, rho = joint(S); h = np.array([minor(J, 1j*a, b, t) for a, b in zip(th, rho)]); r = max(1, abs(th).max())
            size = max(abs(minor(J, v, b, t)) for v in (r+1, 1j*(r+1)+.5, -r-2) for b in (rho.max(), rho.min()))
            W = S.move(0)@S.move(1); worst = max(worst, abs(W@(U*h.conj())-(-1)**(t[0]+t[1])*(U*h)).max()/size); lines += S.n; vals += list(abs(h)/size)
            if chis(t)[2]: most = max(most, int((abs(h)/size < 1e-9).sum()))
        vals = np.sort(vals); gap = vals[vals >= 1e-9].min()
        print('  J=%d: %d sets, %d joint lines, largest relative error %.1e; lines missed with unequal Casimir sums: at most %d, the bound is %d (smallest nonzero |H| %.0e)' % (J, sets, lines, worst, most, J*(J-1)//2, gap))

def leading(top=6):
    import sympy as s
    v, z, x = s.symbols('v z t'); U, V, m, n, h = s.symbols('U V m n h'); cnt = [0, 0]
    for J in range(1, top+1):
        CJ = J*(J+1)
        for R in range(1, J+1):
            col = lambda j: s.Poly(s.expand((v*v-1)**2*s.diff(v**j, v, 2)+2*(v*v-1)*(2*v+z)*s.diff(v**j, v)+((2-CJ)*v**2+(2*z+2*R*x)*v+z**2+CJ-1-R**2-x**2)*v**j), v)
            H = s.Matrix(J, J, lambda i, j: col(j).nth(i+1)).det(method='domain-ge')/2**J; a, b = 0, s.Integer(1)
            for k in range(J-R):
                q = k+R; a, b = b, s.expand((z*b+q*s.Rational(k*(k+2*R), q*q*(4*q*q-1))*(q*q-x*x)*a)/(q+1))
            assert s.expand(H-s.Rational(math.factorial(2*J), 2**J*math.factorial(R))*b*s.prod([z+x+1-R+2*i for i in range(R)])) == 0; cnt[0] += 1
        pair = lambda d: (((1+d*h)**2-h*h)/4, ((1-d*h)**2-h*h)/4); (a, b), (c, d) = pair(m), pair(n)
        wt = lambda p, q, e: s.expand((v**2+2*e*h*v-4*p)*(v**2+2*e*h*v-4*q)); pm, pp = wt(a, b, -1), wt(c, d, 1)
        tau = 2*v**4+4*(CJ*h**2-a-b-c-d)*v**2-8*h**2*U*v+8*(a+b)*(c+d)+4*h**2*(V-CJ-m**2-n**2+1)
        cols = [s.Poly(s.expand(pm*(v-2*h)**j+pp*(v+2*h)**j-tau*v**j), h) for j in range(J)]
        assert all(g.nth(0) == 0 == s.expand(g.nth(1)) for g in cols)
        M0, M1 = (s.Matrix(J, J, lambda i, j: s.Poly(cols[j].nth(k)/8, v).nth(i+1)) for k in (2, 3))
        F0 = U**(J % 2)*s.prod([U**2+r*r*(r*r-V) for r in range(J-1, 0, -2)]); assert s.expand(M0.det(method='domain-ge')-F0) == 0
        G0 = s.cancel(2/(m*m-n*n)*sum(s.Matrix.hstack(*[(M1 if i == j else M0)[:, i] for i in range(J)]).det(method='domain-ge') for j in range(J)))
        for R in range(J-1, 0, -2):
            L = s.prod([x+1-R+2*i for i in range(R)])/s.factorial(R)*s.prod([s.Rational(k*k-R*R, k*(4*k*k-1)*(k+1))*(k*k-x*x) for k in range(R+1, J+1, 2)])
            rhs = -s.Rational(math.factorial(2*J), 2**J)*(J+1)*(2*J+1)*(R*R+x*x-1)*L/(((R-1)**2-x*x)*((R+1)**2-x*x))
            assert s.cancel(G0.subs({U: R*x, V: R*R+x*x})-rhs) == 0; cnt[1] += 1
    print('exact polynomial identities up to J=%d: %d cases of the limit formula, the factors of F_0, and %d cases of the formula for G_0' % (top, cnt[0], cnt[1]))

def grid(t, J):                                  # the block of 4T/A, from Low Levels at Fixed Common Spin, eq. (2.3)
    a, b, c, d = half(t); A = 1+sum(t)/4; m, n = abs(a-b), abs(c-d); p, q = a+b+1, c+d+1
    sites = [(l, k) for l in np.arange(m, p) for k in np.arange(n, q) if abs(l-k) <= J <= l+k]; ix = {s: i for i, s in enumerate(sites)}; K = np.zeros((len(sites),)*2)
    f = lambda l, p, m: math.sqrt((p*p-l*l)*(l*l-m*m)/(4*l*l-1)) if l > .5 else 0.
    for (l, k), i in ix.items():
        e = l-k; w = math.sqrt((l+k-J)*(l+k+J+1))/A
        if (l-1, k) in ix: j = ix[l-1, k]; K[j, i] = f(l, p, m)*math.sqrt((J+e)*(J-e+1))*w; K[i, j] = -K[j, i]
        if (l, k-1) in ix: j = ix[l, k-1]; K[j, i] = f(k, q, n)*math.sqrt((J-e)*(J+e+1))*w; K[i, j] = -K[j, i]
    src = [i for (l, k), i in ix.items() if round(J+l-k) % 2]; out = [i for i in range(len(sites)) if i not in set(src)]
    return np.linalg.svd(K[np.ix_(out, src)], compute_uv=False), A
def exceptions(limit=12):
    """J=3, equal pair sums, different pairs: on which spins is a nonzero level lost?"""
    for _ in range(20):
        t, S = draw(6, 3); g, A = grid(t, 3); w = np.linalg.eigvalsh(S.T()); w = np.sort(w[w > 1e-7])*4/A; g = np.sort(g[g > 1e-7]); assert len(g) == len(w) and (abs(g-w) < 1e-9).all()
    found = []; tried = 0
    for s2 in range(3, 4*limit+1):               # s2 = 2(a+b), each spin at most limit
        A = 1+s2/2
        for a2 in range((s2+1)//2, min(s2, 2*limit)+1):
            for c2 in range((s2+1)//2, a2):
                m, n = a2-s2/2, c2-s2/2; D, B = (m*m-n*n)**2, m*m+n*n; U2 = -12+(5*D+8*B-64)/(4*A*A)
                if U2 >= 0: continue
                tried += 1; g, _ = grid((a2, s2-a2, c2, s2-c2), 3); target = 2*math.sqrt(-U2)
                if len(g) == 0 or abs(g-target).min() > 1e-9: continue
                t = (a2, s2-a2, c2, s2-c2); S = Spins(t, 6); _, th, rho = joint(S); r = max(1, abs(th).max()); size = max(abs(minor(3, e, b, t)) for e in (r+1, -r-2) for b in (rho.max(), rho.min()))
                lost = sum(abs(th[i]) > 1e-7 and abs(minor(3, 1j*th[i], rho[i], t)) < 1e-10*size for i in range(S.n)); found.append((half(t), 'lost: %d' % lost))
    return tried, found
def window():
    """the leading phase at moderate spins, on the three lowest positive levels"""
    for J, t in ((1, (11, 12, 12, 9)), (2, (12, 12, 12, 10)), (3, (11, 12, 11, 10)), (2, (14, 14, 14, 10))):
        S = Spins(t, 2*J); U, th, rho = joint(S); a, b, c, d = half(t); A = 1+sum(t)/4; z, m, n = a+b-c-d, a-b, c-d; W = S.move(0)@S.move(1); out = []
        for i in [i for i in np.argsort(th) if th[i] > 1e-6][:4]:
            w = np.sqrt(8/A**2*(rho[i]-(C(t[0])+C(t[1]))*(C(t[2])+C(t[3]))/4)+J*(J+1)+m*m+n*n-1+4j*th[i]/A); r, p = round(w.real), w.imag
            if not 1 <= r <= J: continue
            e = (-1)**(t[0]+t[1])*np.prod([(z+1-r+2*g+1j*p)/(z+1-r+2*g-1j*p) for g in range(r)]); q = U[:, i].conj()@W@U[:, i]; out.append('r=%d p=%.3f: %.3f%+.3fi, leading %.3f%+.3fi' % (r, p, q.real, q.imag, e.real, e.imag))
        print('  J=%d, spins %s, z=%g: ' % (J, half(t), z)+'; '.join(out))
def identical(sets=60):
    worst = 0; miss = 0
    for J in (1, 2, 3):
        for _ in range(sets):
            p, q = (int(x) for x in rng.integers(1, 9, 2))
            if p+q < J: continue
            S = Spins((p, q, p, q), 2*J)
            if S.n == 0: continue
            P = np.zeros((len(S.states),)*2)
            for m, i in S.index.items(): P[S.index[(m[2], m[3], m[0], m[1])], i] = 1
            swap = S.V.T@P@S.V; W = S.move(0)@S.move(1); worst = max(worst, abs(W-swap).max()); U, th, rho = joint(S); r = max(1, abs(th).max())
            size = max(abs(minor(J, v, b, S.spins)) for v in (r+1, -r-2) for b in (rho.max(), rho.min()))
            for i in range(S.n):
                e = (U[:, i].conj()@swap@U[:, i]).real
                if e*(-1)**(p+q+J) < 0: assert abs(minor(J, 1j*th[i], rho[i], S.spins)) < 1e-9*size; miss += 1
    print('identical pairs: the double move is the exchange of the pairs, error %.1e; all %d lines with the other sign are missed' % (worst, miss))
# --- the common spin as 2J spinors -------------------------------------------------------------
def single(t):                                   # Jx,Jy,Jz for the doubled spin t, orthonormal
    m = t/2-np.arange(t+1); p = np.zeros((t+1, t+1))
    for i in range(t): p[i, i+1] = math.sqrt(t/2*(t/2+1)-m[i+1]*(m[i+1]+1))
    return [(p+p.T)/2+0j, (p-p.T)/2j, np.diag(m)+0j]
PAULI = [2*x for x in single(1)]
def site(t, i, dims):
    L, R = np.eye(int(np.prod(dims[:i]))), np.eye(int(np.prod(dims[i+1:]))); return [np.kron(np.kron(L, o), R) for o in single(t)]
class Sector:
    """the multiplicity space of four outer spins (doubled, order a,c,b,d) and the doubled common spin j"""
    def __init__(s, t, j):
        dims = [x+1 for x in t]; s.t, s.j = t, j; s.S = [site(x, i, dims) for i, x in enumerate(t)]; F = [sum(q[k] for q in s.S) for k in range(3)]
        w = np.rint(2*np.diag(F[2]).real).astype(int); idx = np.where(w == j)[0]; up = (F[0]+1j*F[1])[:, idx]; s.n = len(w)
        if len(idx): _, sv, v = np.linalg.svd(up); N = v[(sv > 1e-9).sum():].conj().T
        else: N = np.zeros((0, 0))
        s.V = np.zeros((s.n, N.shape[1]), complex); s.V[idx] = N; s.mult = N.shape[1]; s.down = F[0]-1j*F[1]
    def state(s):                                # the invariant vectors, with one index for every spinor
        out = np.zeros((s.n, 2**s.j, s.mult), complex); cur = s.V.copy()
        for k in range(s.j+1):
            pos = list(itertools.combinations(range(s.j), k))
            for c in pos: out[:, sum(0 if i in c else 1 << (s.j-1-i) for i in range(s.j)), :] += (-1)**k/math.sqrt(len(pos)*(s.j+1))*cur
            if k < s.j: cur = s.down@cur/math.sqrt((k+1)*(s.j-k))
        return out
    def string(s, pair, k, u):                   # G_{pair,k}(u) on all invariant vectors
        X = [s.S[pair[0]][i]+s.S[pair[1]][i] for i in range(3)]; v = s.state()
        for i in range(k, 0, -1):
            sh = v.reshape(s.n, 2**(i-1), 2, 2**(s.j-i), s.mult); v = (u+i)*sh
            for a in range(3): v = v+np.einsum('xy,st,yltrm->xlsrm', X[a], PAULI[a], sh, optimize=True)
            v = v.reshape(s.n, 2**s.j, s.mult)
        return v
    def tau(s, xi):                              # coefficients of the trace polynomial, lowest first
        I = np.eye(2*s.n); P = [I+0j]
        for q, x in zip(s.S, xi):
            M = sum(np.kron(PAULI[k], q[k]) for k in range(3))-x*I; Q = [0*I for _ in range(len(P)+1)]
            for i, p in enumerate(P): Q[i] = Q[i]+p@M; Q[i+1] = Q[i+1]+p
            P = Q
        return [s.V.conj().T@(p[:s.n, :s.n]+p[s.n:, s.n:])@s.V for p in P]
def shifted_minor(k, xi, t, tau):                # K_A on one joint line
    P = np.polynomial.polynomial; q = lambda i, e: P.polysub(P.polymul([-xi[i], 1], [e-xi[i], 1]), [C(t[i])]); m, p = P.polymul(q(0, -1), q(2, -1)), P.polymul(q(1, 1), q(3, 1)); M = np.zeros((k, k), complex)
    for h in range(k):
        f = P.polysub(P.polyadd(P.polymul(m, P.polypow([-1, 1], h)), P.polymul(p, P.polypow([1, 1], h))), P.polymul(tau, [0]*h+[1])); M[:, h] = np.concatenate([f, np.zeros(k+5)])[1:k+1]
    return np.linalg.det(M)/2.0**k if k else 1.
def eigenlines(mats):                            # common eigenvectors of commuting matrices
    _, U = np.linalg.eig(sum(c*x for c, x in zip((.37, .71, .19, .83, 0.), mats))); Ui = np.linalg.inv(U); return U, Ui, [np.diag(Ui@x@U) for x in mats]
def overlap(per=20, top=6):
    worst = cnt = lines = halfodd = 0
    for j in range(1, top+1):
        got = 0
        while got < per:
            t = tuple(int(x) for x in rng.integers(0, 4, 4))
            if (sum(t)-j) % 2 or sum(t) < j: continue
            s = Sector(t, j)
            if s.mult == 0: continue
            got += 1
            for k in range(j+1):
                u, w = (0., 0.) if 2*k == j and got % 2 else (.31, -.47)
                U, Ui, d = eigenlines(s.tau((0, -u, w-u, w-j/2+k)))
                K = U@np.diag([shifted_minor(k, (0, -u, w-u, w-j/2+k), t, np.array([x[i] for x in d])) for i in range(s.mult)])@Ui
                O = np.einsum('xsm,xsl->ml', s.string((1, 2), k, w).conj(), s.string((0, 1), k, u)); pred = (-1)**k*math.factorial(j)/(2**k*math.factorial(j-k))*O
                worst = max(worst, abs(K-pred).max()/max(1, abs(pred).max())); cnt += 1; lines += s.mult; halfodd += j % 2
    print('the overlap formula for every split: %d matrices (%d with half-odd J), %d joint lines, largest relative error %.1e' % (cnt, halfodd, lines, worst))
def factor(s, pairs, r, t):                      # B_r(t;p,q) on the spins p,q of two pairs of sites
    sq = lambda i, j: s.V.conj().T@sum((s.S[i][a]+s.S[j][a])@(s.S[i][a]+s.S[j][a]) for a in range(3))@s.V
    x, y = (sq(*p) for p in pairs); _, U = np.linalg.eigh(x+.3717*y); val = []
    for i in range(s.mult):
        p, q = (math.sqrt(.25+max((U[:, i].conj()@z@U[:, i]).real, 0))-.5 for z in (x, y)); p, q = round(2*p)/2, round(2*q)/2
        val.append(np.prod([t+h for h in np.arange(-p, q-r+.25)])/np.prod([t+h for h in np.arange(-q-r, p+.25)]))
    return U@np.diag(val)@U.conj().T
def splits(per=20, top=6):
    worst = cnt = 0
    for j in range(1, top+1):
        got = 0
        while got < per:
            t = tuple(int(x) for x in rng.integers(0, 4, 4))
            if (sum(t)-j) % 2 or sum(t) < j: continue
            s = Sector(t, j)
            if s.mult == 0: continue
            got += 1
            for k in range(j+1):
                l, r, u, w = j-k, j/2-k, .31, -.47; xi = (0, -u, w-u, w-r); U, Ui, d = eigenlines(s.tau(xi)); rd = [np.array([x[i] for x in d]) for i in range(s.mult)]
                L = U@np.diag([shifted_minor(k, xi, t, x) for x in rd])@Ui
                R = U@np.diag([shifted_minor(l, (xi[1], xi[0], xi[3], xi[2]), (t[1], t[0], t[3], t[2]), x) for x in rd])@Ui
                R = (-1)**l*2.0**(l-k)*math.factorial(k)/math.factorial(l)*factor(s, ((0, 3), (1, 2)), r, r-w)@factor(s, ((0, 1), (2, 3)), r, u)@R
                worst = max(worst, abs(L-R).max()/max(1, abs(L).max())); cnt += 1
    print('Theorem 4.1 for every split with shifts: %d matrices, largest relative error %.1e' % (cnt, worst))
def halves(j):                                   # the spin e of 2J spinors: orthonormal bases
    T = [sum(site(1, i, [2]*j)[a] for i in range(j)) for a in range(3)]; w, U = np.linalg.eigh(sum(x@x for x in T)); return {e: U[:, abs(w-e*(e+1)) < 1e-6] for e in range(j//2+1)}
def weight(p, q, J, e):
    d, t = p-q, p+q+1; F = math.factorial(e)/math.factorial(2*e)*np.prod([(i-d)*(t+i) for i in range(1-e, e, 2)])
    return F*F*np.prod([s*(s*s-d*d)*(t*t-s*s)/(2*(2*s-1)*(s-e)*(s+e+1)) for s in range(e+1, J+1)])
def weights(top=4, spins=8):
    worst = cnt = pos = 0
    for J in range(1, top+1):
        P = halves(2*J)
        for p, q in itertools.product(range(spins), repeat=2):
            if (p+q) % 2 or abs(p-q) > 2*J or p+q < 2*J: continue
            G = Sector((p, 0, 0, q), 2*J).string((0, 1), J, 0)
            for e in range(abs(p-q)//2, J+1):
                f = weight(p/2, q/2, J, e); worst = max(worst, abs(np.linalg.norm(np.einsum('xsm,se->xem', G, P[e].conj()))**2-f)/max(1, f)); cnt += 1; pos += f > 1e-12; assert (f > 1e-12) == ((p-q)//2 % 2 == e % 2)
    print('the weights: %d channels, %d of them positive, exactly those of the right parity; largest relative error %.1e' % (cnt, pos, worst))
def channels(t, J):
    s = Sector(t, 2*J); G, H, P = s.string((0, 1), J, 0), s.string((1, 2), J, 0), halves(2*J); d = s.tau((0, 0, 0, 0)); T, Q = 1j*d[1]/2, d[0]/2
    M = [np.einsum('xem,xel->ml', np.einsum('xsm,se->xem', H, P[e].conj()).conj(), np.einsum('xsm,se->xem', G, P[e].conj())) for e in range(J+1)]
    _, U = np.linalg.eigh((T+T.conj().T)/2+.377*(Q+Q.conj().T)/2); return M, U, np.einsum('ia,ij,ja->a', U.conj(), T, U).real, np.einsum('ia,ij,ja->a', U.conj(), Q, U).real
def lost():
    M, U, th, rho = channels((1, 3, 6, 4), 3)
    for i in range(len(th)):
        if abs(4*th[i]**2-201) < 1e-7:
            m = [U[:, i].conj()@x@U[:, i] for x in M]; x, y = 117/5-1404/335*1j*th[i], 603/100-27/25*1j*th[i]; ph = (41+24j*th[i])/175
            print('  a,b,c,d = 1/2,3,3/2,2, J=3, 4T^2=201, 4Q=%.6f: the four channels agree with (1.18) within %.0e, their sum is %.0e, each gives the phase within %.0e' % (4*rho[i], max(abs(p-q) for p, q in zip(m, (x, y, -x, -y))), abs(sum(m)), max(abs(-z/z.conjugate()-ph) for z in m)))
    M, U, th, rho = channels((3, 3, 3, 3), 2); dead = sum(abs(th[i]) > 1e-8 and all(np.linalg.norm(x@U[:, i]) < 1e-9 for x in M) for i in range(len(th)))
    print('  four spins 3/2, J=2: %d of the %d lines with T not zero are lost, and there every channel vanishes' % (dead, (abs(th) > 1e-8).sum()))

if __name__ == '__main__':
    exact_phase(); recoupling(); overlap(); splits(); weights(); lost(); identical()
    print('the phase identity with the determinant, outer spins up to 4:'); determinant()
    leading()
    window()
    tried, found = exceptions(); print('J=3, equal pair sums, different pairs, spins up to 12: %d candidates for T, %d of them are levels of T: %s' % (tried, len(found), found))
