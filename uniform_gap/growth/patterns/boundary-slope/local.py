"""The Taylor coefficients at x = 0 of the determinant C_n, for the paper "The Slope of the Boundary Determinant".

python -I -B local.py > local.txt        about ten minutes

The functions kernels and local are by OpenAI's Codex, from its program Profile.py, with small changes. They compute the
first eight coefficients of log C_n in ball arithmetic. The rest compares them with Section 8 of the paper. No proof uses
this program. Needs python-flint and mpmath.
"""
from math import factorial

import mpmath as mp
from flint import arb as R, arb_series as S, ctx


def kernels(n, D):
    """the numbers M_j(l) of the earlier paper with their derivatives in l"""
    # Only the first D shifts above each diagonal can contribute.
    N = 2*n+D
    nu = R(n)-R(1)/2
    A = nu*(nu+1)
    L, ak = 1, R(1)
    for k in range(1,n+1):
        ak = ak*(k-1-nu)*(k+nu)/k**2
        L = max(L, 2*int(float(abs(ak)*k))+2)
        assert abs(ak)*k < L

    def seed(b):
        B = int(float(b[0]))
        assert b[0] >= B and B >= 4
        K = (45+2*D)*B
        a = 1/b
        s = t = S([0])
        for k in range(K):
            s = s+a
            t = t+k*a
            a = a*((k-nu)*(k+nu+1)*(2*k+1))/(2*(k+1)**2*(b+k+1))
        err = L*R(factorial(K))*R(factorial(B-3))/R(factorial(B+K-2))
        e = S([R(0,err*2**i) for i in range(ctx.cap)])
        return s+e, t+e

    odd = {}
    for offset in (0,1):
        b2 = (4 if n < 50 else 7)*N+10+offset
        b = S([R(b2)/2,R(1)/2])
        s,t = seed(b)
        while b2 >= 2:
            if b2 <= N+1:
                odd[b2] = t
            if b2 <= 3:
                break
            u = ((R(1)/2-A)*t-A*s/2)/(b-R(3)/2)
            s,t = (b*s+t)/(b-1), (b*t+u)/(b-1)
            b2 -= 2
            b = b-1

    even = {}
    for b2 in range(3,N+2):
        b = S([R(b2)/2,R(1)/2])
        even[b2] = -A*b.gamma()*(b-1).gamma()*(b+1+nu).rgamma()*(b-nu).rgamma()
    shifts = {}
    for j in range(1,D+1):
        new = {}
        for b2,a in odd.items():
            l = b2-j-1
            if l < 0:
                continue
            shifts[l,j] = a*((-1)**j)/j
            if b2+2 in odd:
                b = S([R(b2)/2,R(1)/2])
                new[b2+2] = (b*a+(R(j)/2-b-1)*odd[b2+2])*2/j
        odd,even = even,new
    for l in range(N+1):
        p = S([R(l+1)/2,R(1)/2])
        shifts[l,0] = p.gamma()**2*(p-nu).rgamma()*(p+nu+1).rgamma()/2
    return shifts


def local(n, D=8):
    """the coefficients of log Z_n(t / sqrt(n)) up to t^D"""
    ctx.prec = (D+4)*12*n+500
    ctx.cap = D//2+2
    M = kernels(n,D)
    rows = []
    for i in range(n):
        # a[k][m] is the coefficient of x^(2i+k) (log x)^m/m!.
        a = [[R(0) for m in range(D//2+1)] for k in range(D+1)]
        a[0][0] = R(1)
        for k in range(1,D+1):
            l = 2*i+k
            d = int(l%2 == 0 and l < 2*n)
            for j in range(1,k+1):
                v = M[l-j,j]
                for m in range((k-j)//2+1):
                    a[k][m] -= sum(v[r-m]*a[k-j][r] for r in range(m,(k-j)//2+1))
            v = M[l,0]
            if d:
                assert a[k][k//2] == 0
            for m in range(k//2-d,-1,-1):
                a[k][m+d] = (a[k][m]-sum(v[r-m]*a[k][r] for r in range(m+d+1,k//2+1)))/v[d]
            if d:
                a[k][0] = R(0)
        rows.append(a)

    ctx.cap = D+1
    J = []
    for i,a in enumerate(rows):
        row = []
        for j in range(n):
            row.append(S([v[0] for v in a])/factorial(j))
            for k,v in enumerate(a):
                a[k] = [(2*i+k)*w+y for w,y in zip(v,v[1:]+[0])]
        J.append(row)
    W = S([1])
    for i in range(n):
        W *= J[i][i]
        for j in range(i+1,n):
            t = J[j][i]/J[i][i]
            for k in range(i+1,n):
                J[j][k] -= t*J[i][k]
    W /= 2**(n*(n-1)//2)
    assert W[0].contains(1)
    # the coefficients a_(n,k) of log Z_n(t / sqrt(n)), where Z_n = C_n / sqrt(1 + x)
    X = S([0, 1]) / R(n).sqrt()
    F = W(X).log() + (2 * n * n - R(1) / 2) * (1 + X).log()
    for k in range(1, D + 1):
        assert F[k].rad() < 1e-12
    return [mp.mpf(F[k].mid().str(30, radius=False)) for k in range(1, D + 1)]


def limits():
    """the Taylor coefficients of log(Phi(t^2))/2 and of the correction c(t) in (8.1)"""
    K = 12
    e = mp.taylor(lambda t: mp.exp(t * t) * mp.erfc(t), 0, K)
    mul = lambda a, b: [mp.fsum(a[i] * b[k - i] for i in range(k + 1)) for k in range(K + 1)]
    shift = lambda a, s: [mp.mpf(0)] * s + a[:K + 1 - s]
    inv = [1 / e[0]]
    for k in range(1, K + 1):
        inv.append(-mp.fsum(e[i] * inv[k - i] for i in range(1, k + 1)) / e[0])
    u = [x / mp.sqrt(mp.pi) for x in inv]
    u2 = mul(u, u)
    one = [mp.mpf(1)] + [mp.mpf(0)] * K
    a = [mp.mpf(0)]
    for k in range(1, K + 1):                      # log e from e' = (log e)' e
        a.append((k * e[k] - mp.fsum(j * a[j] * e[k - j] for j in range(1, k))) / (k * e[0]))
    q = mp.mpf(1)
    parts = ((q / 4, one, 2), (q / 4, one, 4), (-3 * q / 16, u, 1), (-3 * q / 8, u, 3), (q / 8, u2, 2))
    c = [mp.fsum(f * shift(v, s)[k] for f, v, s in parts) for k in range(K + 1)]
    return [x / 2 for x in a[1:9]], c[1:9]


if __name__ == "__main__":
    mp.mp.dps = 30
    NS = (10, 20, 40, 64)
    A = {}
    for n in NS:
        A[n] = local(n)
        print(f"n = {n}: a_(n,1), ..., a_(n,8):", *(mp.nstr(x, 9) for x in A[n]), flush=True)
    a, c = limits()
    print("the limits from (1.8):          ", *(mp.nstr(x, 9) for x in a))
    print("n (a_(n,k) - a_k), extrapolated to n = infinity with the four values of n, and the coefficient of c(t) in (8.1)")
    for k in range(8):
        y = mp.mpf(0)
        for n in NS:
            w = n * (A[n][k] - a[k])
            for m in NS:
                if m != n:
                    w *= mp.mpf(n) / (n - m)
            y += w
        print(f"   k = {k + 1}:", mp.nstr(y, 9), mp.nstr(c[k], 9), " difference", mp.nstr(y - c[k], 2))
