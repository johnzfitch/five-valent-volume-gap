"""Recalculate trial.txt using angular powers of sin^2(t/2) and radial interpolation."""
from flint import fmpq as Q, fmpq_poly as Poly, fmpz_poly as Z
from pathlib import Path
from math import comb
if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def weights(n):
    """Integrate a polynomial of degree below n on [0,1] using evaluations 0..n-1."""
    u = Z([0,1])
    product = Z([1])
    for j in range(n):
        product *= u-j
    w = []
    for j in range(n):
        factor = product//(u-j)
        w.append(sum(Q(a,k+1) for k,a in enumerate(factor.coeffs()))/factor(j))
    for r in range(n):
        assert sum(a*j**r for j,a in enumerate(w))==Q(1,r+1)
    return w


def check(path):
    rows = iter(path.read_text(encoding="ascii").splitlines())
    n,d,cells = map(int,next(rows).split())
    assert (n,d,cells)==(224,8,173)
    y = Z([0,1])
    # sin((i+1/2)t)/sin(t/2), y=sin(t/2)^2
    modes = [Z([1]),3-4*y]
    for k in range(2,n):
        modes.append((2-4*y)*modes[-1]-modes[-2])
    y = Poly(y)
    # Normalize angular integration by pi. Use a common denominator.
    r = 2*n+16
    moments = [comb(2*j,j)*4**(r-j) for j in range(r+1)]

    def mean(f):
        assert f.degree()<=r
        return Q(sum(a*m for a,m in zip(f.numer().coeffs(),moments)),f.denom()*4**r)

    quadrature = weights(2*d+18)
    value = Z()
    mass = cost = Q(0)
    last = 0
    for k in range(cells):
        a,b = map(Q,next(rows).split())
        assert 0<a<b<=1 and (a==last if k else a==Q(1,998))
        last = b
        coeff = []
        for _ in range(d+1):
            data = list(map(int,next(rows).split()))
            assert len(data)==n
            coeff.append(sum(z*f for z,f in zip(data,modes)))
        assert sum((-1)**j*f for j,f in enumerate(coeff))==value
        value = sum(coeff)
        for u,weight in enumerate(quadrature):
            # Clenshaw recurrence for the trial polynomial and its u derivative.
            p = q = l = m = Z()
            t = 2*u-1
            for f in coeff[:0:-1]:
                p,q,l,m = f+2*t*p-q,p,4*p+2*t*l-m,l
            P = Poly(coeff[0]+t*p-q)
            Pu = Poly(2*p+t*l-m)
            x = a+u*(b-a)
            v = x**3*P
            vx = 3*x**2*P+x**3*Pu/(b-a)
            H = (1-x)**2+4*x*y
            Hx = 2*(x-1)+4*y
            F = H**2*v
            Fx = 2*H*Hx*v+H**2*vx
            # F here is divided by sqrt(y), LF by sqrt(1-y).
            out = (-x*(Fx+2*y*Fx.derivative()) +
                   y*(1/x-x)/2*((2+2*(x+1/x)*(1-2*y))*F+4*x**2*v))
            mass += (b-a)*weight*mean(y*F**2)/x
            cost += (b-a)*weight*mean((1-y)*out**2)/x
    assert not value and next(rows,None) is None and last==1 and mass>0 and cost>0
    ratio = 4*cost/mass
    assert Q(30891403504,10**10)**2<ratio<Q(30891403505,10**10)**2
    print("PASS. Arcsine moments with",len(quadrature),"radial nodes per interval.")
    print("3.0891403504 < trial quotient < 3.0891403505")
    return ratio


if __name__=="__main__":
    path = Path(__file__).with_name("trial.txt")
    independent = check(path)
    # Compare only after the direct inequalities have passed.
    import runpy
    direct = runpy.run_path(str(path.with_name("verify.py")))["read"](path)
    assert direct==independent
    print("PASS. Both methods give the same rational square.")
