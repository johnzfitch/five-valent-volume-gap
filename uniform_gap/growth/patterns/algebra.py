"""Exact local identities. No limit or operator domain is inferred by CAS."""
from sympy import symbols, diff, cancel, log, expand, prod
from itertools import combinations_with_replacement

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def zero(f):
    result = cancel(f)
    assert result == 0, result


def check_kernel():
    s, y, a, b = symbols("s y a b")
    z = (s*s-a*a)*(b*b-y*y)/((s*s+y*y)*(a*a+b*b))
    K = 4*s*y/(s*s+y*y)**2
    zero(diff(z,s)*diff(z,y)+K*z*(1-z))
    zero(diff(z,s,y)+K*(1-2*z))
    zero(1-z-(s*s+b*b)*(a*a+y*y)/((s*s+y*y)*(a*a+b*b)))
    print("PASS. Differential identities for the Riemann kernel.")


def check_left():
    # Formal derivatives with X=a-1, x=a*r^2-1, d=a(1-r^2).
    # psi is divided by sqrt(d/pi) before testing the PDE.
    a,r,z = symbols("a r z")
    d = a*(1-r*r)
    S = 1+r*r
    D = a*S-2

    def dr(f):
        return diff(f,r)+diff(f,z)/(1-r*r)

    def dx(f):
        return dr(f)/(2*a*r)-f/(2*d)

    def dX(f):
        return diff(f,a)-r*dr(f)/(2*a)+f/(2*d)

    p = a*(S*z-r)/2
    zero(dX(p)+dx(p)-z)
    for f,h in ((z,0),(p,0),((a*r-2*z)/D,1)):
        zero(dX(dx(f))-(1/(4*d*d)+h*(h+1)/D**2)*f)
    print("PASS. Both adjoint equations and the common primitive.")
    base = (1/r-r)**2*z**2 + 2*(1/r+r)*z + r**2 + 2*log(1-r*r)
    zero(dr(base)-2*S*(r*r-(1-r*r)*z**2)/r**3)
    # Reciprocal arcsine moments of D. Expand a times the squared difference.
    u = z-r/S
    A0,A1,A2 = S/r**2,2/S,S/(4*r*r)
    zero((a*r-2*z)/D-r/S+2*u/D)
    reduced = 2*(1-r*r)/r*((z*z-(r/S)**2)*A0+4*r/S*u*A1-4*u*u*A2)
    prim = -4*(1-r*r)**2/(r*S)
    zero(reduced-dr(prim)*u)
    zero(-prim*dr(u)-16*r*(1-r*r)/S**3)
    zero(dr(8*r*r/S**2)-16*r*(1-r*r)/S**3)
    print("PASS. Mass primitives and the boundary difference of 2.")
    b = symbols("b")
    w = 1-a*a-b*b
    div = diff((1-a)*log(w),a)+diff((1-b)*log(w),b)
    zero(-log(w)+(1-a-b)/w-1-div/2)
    print("PASS. Divergence for the regularized right mass.")


def check_selection():
    lam = symbols("lam")
    for d in range(24):
        # Leading-principal-minor recursion for the moment chain.
        p,q=1,lam
        for j in range(1,d+1):
            p,q=q,expand(lam*q-4*j*(d+1-j)*p)
        zero(q-prod(lam-2*(d-2*j) for j in range(d+1)))
    print("PASS. Moment-chain characteristic polynomial for degrees 0 to 23.")
    checks = 0
    for t in combinations_with_replacement(range(-24,25),3):
        if (t[2]-t[0])%2 or (t[1]-t[0])%2:
            continue
        lists = [{i for i in range(60) if i<k or i>=abs(k) and (i-k)%2==0}
                 for k in t]
        for i in range(3):
            u,v = t[i-1],t[i-2]
            m,n2 = abs(u-v)//2,abs(u+v+1)
            left = {(abs(n2-2*m+2+4*j)-1)//2 for j in range(m)}
            assert left == lists[i-1] ^ lists[i-2] and len(left)==m
            if (u>=0)==(v>=0):
                h = (n2-1)//2
                assert [h-m,h+m] == sorted([max(k,-k-1) for k in [u,v]])
            checks += 1
    print("PASS.",checks,"oriented shifts. Symmetric difference and absolute indices.")


if __name__=="__main__":
    check_kernel()
    check_left()
    check_selection()
