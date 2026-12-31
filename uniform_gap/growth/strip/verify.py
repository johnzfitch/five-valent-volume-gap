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
    n,degree,cells=map(int,next(rows).split())
    assert n>=2 and degree>=1 and cells>=1
    u=Poly([0,1])
    T=[Poly([1]),2*u-1]
    for r in range(2,degree+1):
        T.append(2*T[1]*T[-1]-T[-2])
    endpoint=[0]*n
    mass=cost=Q(0)
    last=Q(0)
    for k in range(cells):
        a,b=map(Q,next(rows).split())
        assert 0<a<b<=1 and (k==0 or a==last)
        last=b
        x=a+(b-a)*u
        p=[Poly() for i in range(n)]
        for t in T:
            line=list(map(int,next(rows).split()))
            assert len(line)==n
            p=[f+v*t for f,v in zip(p,line)]
        assert [f(0) for f in p]==endpoint
        endpoint=[f(1) for f in p]
        v=[x**3*f for f in p]

        def h(g):
            return [(1+x**2)*f-x*d for f,d in zip(g+[Poly()],cos2(g))]
        F=h(h(v))
        G=[2*x*f+(1+x**2)*d+4*x**3*y
           for f,d,y in zip(F+[Poly()],cos2(F),v+[Poly()]*3)]
        potential=[quotient((1-x**2)*r,8*x**2) for r in sin2(G)]
        out=[y-(2*i+1)*x*f.derivative()/(b-a)
             for i,(y,f) in enumerate(zip(potential,F+[Poly()]*2))]
        mass+=(b-a)*energy(F,x)
        cost+=(b-a)*energy(out,x)
    assert next(rows,None) is None and mass>0 and cost>0
    assert last==1 and not any(endpoint)
    print("sine modes",n,"degree",degree,"intervals",cells)
    return 4*cost/mass


if __name__=="__main__":
    from math import isqrt
    ratio=read(Path(__file__).with_name("trial.txt"))
    digits=10**10
    v=isqrt(int(ratio*digits**2))
    assert Q(v,digits)**2<ratio<Q(v+1,digits)**2
    print(v,"< 10^10 times quotient <",v+1)
    assert ratio<Q(309,100)**2
    print("PASS. Limiting quotient below 3.09.")
