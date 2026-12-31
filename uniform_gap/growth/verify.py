"""Exact trial check using rational polynomials and no search or quadrature."""
from pathlib import Path
from flint import fmpq as Q, fmpq_poly as Poly
if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def cos2(v):
    # 2 cos(t) times a half-odd sine series.
    return [v[1]-v[0]]+[v[i-1]+v[i+1] for i in range(1,len(v)-1)]+[v[-2],v[-1]]


def sin2(v):
    # 2 sin(t) times a half-odd sine series, giving cosines.
    return [v[0]+v[1]]+[v[i+1]-v[i-1] for i in range(1,len(v)-1)]+[-v[-2],-v[-1]]


def quotient(f,g):
    a,r=divmod(f,g)
    assert r==0
    return a


def energy(fs,w):
    # Each mode has squared norm pi/2.
    f=quotient(sum(g*g for g in fs),w)
    return sum(v/(i+1) for i,v in enumerate(f.coeffs()))


def read(path):
    rows=iter(path.read_text(encoding="ascii").splitlines())
    n,l,m=map(int,next(rows).split())
    assert n>=2 and l>=1 and m>=1
    x=Poly([0,1])
    T=[Poly([1]),2*x-1]
    for r in range(2,l+1):
        T.append(2*T[1]*T[-1]-T[-2])
    right=[0]*n
    mass=cost=Q(0)
    for k in range(1,m+2):
        # z=exp(-s)=2^-min(k,m) * w
        w=x+int(k<=m)
        z=w*Q(1,2**min(k,m))
        p=[Poly() for i in range(n)]
        for t in T:
            a=list(map(int,next(rows).split()))
            assert len(a)==n
            p=[f+v*t for f,v in zip(p,a)]
        v=[w**3*f/(w(1)**3) for f in p]
        assert [f(1) for f in v]==right
        right=[f(0) for f in v]
        def h(g):
            return [(1+z**2)*f-z*d for f,d in zip(g+[Poly()],cos2(g))]
        F=h(h(v))
        # c^2=2. The inverse h squared cancels before squaring.
        G=[2*z*f+(1+z**2)*d+4*z**3*b
           for f,d,b in zip(F+[Poly()],cos2(F),v+[Poly()]*3)]
        potential=[quotient((1-z**2)*g,8*z**2) for g in sin2(G)]
        out=[p-(2*i+1)*w*f.derivative()
             for i,(p,f) in enumerate(zip(potential,F+[Poly()]*2))]
        mass+=energy(F,w)
        cost+=energy(out,w)
    assert next(rows,None) is None and mass>0 and cost>0
    assert all(f==0 for f in right)
    print("sine modes",n,"degree",l,"intervals",m+1)
    return 4*cost/mass


if __name__=="__main__":
    from math import isqrt
    ratio=read(Path(__file__).with_name("trial.txt"))
    digits=10**10
    v=isqrt(int(ratio*digits**2))
    assert Q(v,digits)**2<ratio<Q(v+1,digits)**2
    print(v,"< 10^10 times quotient <",v+1)
    assert v==31372364472 and ratio<Q(3137237,10**6)**2
    print("PASS. Continuous trial with asymptotic upper bound below 3.137237.")
