"""Exact left angular products and their integrals. Run with python-flint.

Start with the raised basis, change its boundary trace to sines by elimination,
then average in c=cos(t) by partial fractions. No truncation in q or fitting.
"""
from flint import fmpq_poly as P, fmpq as Q, fmpq_mat as Mat, fmpq_mpoly_ctx
from functools import cache
from math import comb
from itertools import combinations_with_replacement

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

x = P([0, 1])
X, c = fmpq_mpoly_ctx.get(("X", "c")).gens()
one = x**0


def lift(j, index2):
    half = index2 % 2
    p = one
    for k in range(1 if half else j+2, index2//2+1):
        mult = Q(2*j+1, 2)+k*x if half else (j+k)*x
        p = (x*x-1)*p.derivative()+mult*p
    return p


def hom(p, a, b):
    return sum(v*a**i*b**(p.degree()-i) for i, v in enumerate(p.coeffs()))


def trace(r2):
    # sin(rt)/sin(t) or sin(rt)/sin(t/2)
    p, q = one, 2*x+(r2 % 2)
    for i in range(1,(r2+1)//2):
        p, q = q, 2*x*q-p
    return p


def profiles(m, n2):
    half = n2 % 2
    modes = [abs(n2-2*m+2+4*j) for j in range(m)]
    Bnum = (X-1)*(1-c) if half else (X*X-1)*(1-c*c)
    b = 1-x if half else 1-x*x
    basis, wall = [], []
    for j in range(m):
        p, q = lift(j,2*m), lift(j,n2)
        wall.append(b**j*p(-x)*q(x))
        basis.append(Bnum**j * hom(p,1-X*c,X-c) * hom(q,1+X*c,X+c))
    size = 1+max(p.degree() for p in wall)
    mat = Mat([[p[i] for p in wall] for i in range(size)])
    inv = (mat.transpose()*mat).inv()*mat.transpose()
    out = {}
    for r in modes:
        t = trace(r)
        a = inv*Mat([[t[i]] for i in range(size)])
        assert sum(a[j,0]*wall[j] for j in range(m))==t
        out[r] = sum(a[j,0]*basis[j] for j in range(m))
    return out, Bnum*(1 if half else 2)


@cache
def cheb(k):
    if k==0:
        return one
    if k==1:
        return x
    return 2*x*cheb(k-1)-cheb(k-2)


@cache
def moment(j):
    # numerator of angular average of (X-c)^-j over S^(2j-1)
    if j==1:
        return one
    p = moment(j-1)
    return ((2*j-3)*x*p-(x*x-1)*p.derivative())/Q(j-1)


def average(M,a,b,r,l):
    # Put all proper fractions over X^d S^f, with X=(q+1/q)/2.
    d = a+b-1 if b else 0
    f = 2*max(a,b)-1
    p = P([])
    assert M.compose(c,X)==M
    for t,u,sign in [(a,b,1),(b,a,-1)]:
        pols = [P([]) for _ in range(t)]
        for (i,k),v in M.compose(X,sign*(X-c)).to_dict().items():
            if k<t:
                pols[k][i] = v
        for j in range(1,t+1):
            v = P([])
            for h in range(t-j+1):
                if h and not u:
                    continue
                k = u+h
                v += pols[t-j-h]*Q(comb(k-1,h) if k else 1,2**k)*x**(d-k)
            p += v*moment(j)*(x*x-1)**((f+1)//2-j)
    # Read off the polynomial part instead of assuming reciprocity.
    C = P([])
    for (i,k),v in M.to_dict().items():
        assert k<=a+b
        if k==a+b:
            C[i]=(-1)**a*v
    assert C==cheb((r+l)//2)-cheb(abs(r-l)//2)
    t = max(C.degree(),p.degree()-d-f,0)
    A, S, B = 1+x*x, 1-x*x, 2*x
    den = A**d*S**f*B**t
    num = sum(w*A**i*B**(t-i) for i,w in enumerate(C.coeffs()))*A**d*S**f
    num += sum(w*A**i*B**(t+d+f-i) for i,w in enumerate(p.coeffs()))
    common = den.gcd(num)
    num,den = num//common,den//common
    return num/den[0],den/den[0]


@cache
def fractions(d,e):
    den = (1+x*x)**d*(1+x)**e
    items=[]
    for j in range(1,d+1):
        b = den//(1+x*x)**j
        items.extend([b,x*b])
    items.extend([den//(1+x)**j for j in range(1,e+1)])
    return Mat([[col[i] for col in items] for i in range(len(items))]).inv()


def integral(num,den,d,e):
    pol,r = divmod(num,den)
    # Return the coefficients of 1, log(2), pi/4.
    z = pol.integral()(1)
    l = p = Q(0)
    coeff = fractions(d,e)*Mat([[r[i]] for i in range(den.degree())])
    u,v = Q(0),Q(1)
    for j in range(1,d+1):
        a, b = coeff[2*j-2,0],coeff[2*j-1,0]
        if j==1:
            l += b/2
        else:
            w=Q(2*j-3,2*j-2)
            u,v = w*u+Q(1,2**j*(j-1)), w*v
            z += b*(1-Q(1,2**(j-1)))/(2*j-2)
        z += a*u
        p += a*v
    for j in range(1,e+1):
        a=coeff[2*d+j-1,0]
        if j==1:
            l += a
        else:
            z += a*(1-Q(1,2**(j-1)))/(j-1)
    return z,l,p


def predicted(m,n,r):
    # n and r doubled. psi(t/2) with the -gamma term suppressed.
    def psi(t):
        if t<=0:
            t=2-t
        return sum((Q(2,j) for j in range(1 if t%2 else 2,t,2)),Q(0))
    a=sum(psi(1+(n+2*m*s+r*t)//2) for s in [-1,1] for t in [-1,1])/2
    return a-psi(r)-psi(r+2),2+2*(n%2),0


def run(m,n):
    pro, factor = profiles(m,n)
    a,b = 2*m-1,n-1
    d,e = (a+b-1 if b else 0), (2*a-1 if n%2 else 0)
    diag=[]
    for r,l in combinations_with_replacement(pro,2):
        num,den = average(factor*pro[r]*pro[l],a,b,r,l)
        assert den==(1+x*x)**d*(1+x)**e
        assert num.degree()==2*d+e+(r+l)//2 and num.leading_coefficient()==1
        assert num[0]==int(r==l)
        assert num(1)==num.derivative()(1)==0 and num.derivative().derivative()(1)!=0
        k=(r+l)//2
        assert x**k*num+P(num.coeffs()[::-1])==den*(1+x**(2*k)-x**r-x**l)
        v=integral((int(r==l)*den-num)//x,den,d,e)
        assert v==(predicted(m,n,r) if r==l else (0,0,0)),(m,n,r,l,v)
        if r==l:
            diag.append((Q(r,2),v[0],v[1]))
    print("m =",m,"n =",Q(n,2),"   (r, rational, log2 coefficient)",diag)
    return m, m*(m-1)//2


if __name__=="__main__":
    n_diag=n_mixed=0
    for m in range(1,5):
        for n2 in list(range(2*m,2*m+5))+list(range(1,2*m,2)):
            z,w=run(m,n2)
            n_diag+=z
            n_mixed+=w
    print("Passed",n_diag,"diagonal and",n_mixed,"mixed entries by exact integration.")
