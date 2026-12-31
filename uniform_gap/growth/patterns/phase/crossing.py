"""Check a transverse double value of the strip, m=1, n=1/2, k=3/2.
All claims of enclosures require this script with assertions enabled.
See crossing.tex for the equations and tail estimates.
"""
from flint import ctx, arb as R, acb as C, fmpq as Q, arb_mat
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

ctx.prec = 920
prec = ctx.prec
N = 430
half = R(1)/2
def box(r):
    return C(R(0,r), R(0,r))
def poly_at(cs,x):
    y = dy = C(0)
    for c in reversed(cs):
        dy, y = y+x*dy, c+x*y
    return y,dy

def first(a,D,H):
    """Y and Z+a*log|z|*Y+1/z, coefficients through N."""
    u0,u1,u2 = C(1),C(0),C(0)
    v0,v1,v2 = C(0),C(-1),C(0)
    us,vs = [u0],[v0]
    for n in range(1,N+1):
        b = a-(2*n-1)*n*half
        den = n*(n+1)
        u = (b*u0+D*u1+H*u2)/den
        v = (b*v0+D*v1+H*v2+a*((2*n+1)*u+(4*n-1)*half*u0))/den
        us.append(u)
        vs.append(v)
        u0,u1,u2 = u,u0,u1
        v0,v1,v2 = v,v0,v1
    return us,vs

def second(a,D,H,e):
    """The two regular series at z=-1, exponents e/2."""
    c0,c1,c2 = C(1),C(0),C(0)
    cs = [c0]
    for n in range(1,N+1):
        l = 2*n+e
        c = (((l*(l-1))*half*half-a+D-H)*c0
             -(D-2*H)*c1-H*c2)*4/(l*(l-1))
        cs.append(c)
        c0,c1,c2 = c,c0,c1
    return cs

def near(cs,sign=1):
    x = sign*half
    y,dy = poly_at(cs,x)
    # Joint bound for all four series, same at either half.
    diff = box(R(1000000)*(R(2)**(-N)))
    return y+diff,dy+diff

def connection(a,D,H):
    assert abs(a)<1 and abs(D)<Q(1,1000) and abs(H)<Q(1,100000000)
    us,vs = first(a,D,H)
    es,os = (second(a,D,H,e) for e in (0,1))
    for cs in (us,vs,es,os):
        assert all(abs(x)<16 for x in cs[-3:])
    e,ed = near(es)
    o,od = near(os)
    od = (od+o)*half.sqrt()
    o *= half.sqrt()
    def data(sign):
        z = sign*half
        u,ud = near(us,sign)
        v,vd = near(vs,sign)
        return (u,ud,v-1/z-a*half.log()*u,
                vd+1/z**2-a*(half.log()*ud+u/z))
    u,ud,v,vd = data(-1)
    r0 = (v*od-vd*o)/(u*od-ud*o)
    r1 = (e*vd-ed*v)/(e*ud-ed*u)
    return r0,r1,data(1)

def further(a,D,H,initial,steps=96,count=N):
    # Move in relative steps of 1/5.
    u,ud,v,vd = initial
    z = half
    ud *= z
    vd *= z
    h = R(1)/5
    for i in range(steps):
        t = z/(1+z)
        q0 = t*(half-a-z*(D+H*z))
        q1 = -t*z*(D+2*H*z)
        q2 = -t*z*z*H
        assert abs(q0)+abs(q1)+abs(q2)<100000
        def step(u,ud):
            cs = [u,ud]
            p,q,b,c = ud,u,C(0),C(0)
            for n in range(count-1):
                r = (-((1+t)*n+2+t*half)*p*(n+1)
                     -(t*half*(2*n+3)*n+q0)*q-q1*b-q2*c)/((n+1)*(n+2))
                cs.append(r)
                p,q,b,c = r,p,q,b
            y,y1 = poly_at(cs,h)
            err = max(abs(x).abs_upper() for x in cs[-4:])
            rad = box(100*count*err*h**count)
            return y+rad,(y1+rad)*(1+h)
        u,ud = step(u,ud)
        v,vd = step(v,vd)
        z *= 1+h
    return z,u,v

def coeff(t,s,p):
    rho = p/100000
    a = C(t,s/4)+(6*rho+rho**2-1)/16
    return a,3*rho/4+rho**2/4,rho**2/4


def residual(t,s,p):
    a,D,H = coeff(t,s,p)
    r0,r1,initial = connection(a,D,H)
    z,u,v = further(a,D,H,initial)
    assert z>19000000 and abs(u)>10**45
    tail = box(R(10)**(-90))
    return [((r1-r0)/a).real,((v/u+tail-r0)/a).real]

def value_and_diff(x, h):
    ys,rows = [],[]
    for i in (0,1):
        q = [x[i], x[2], x[3]]
        y = residual(*q)
        ys.extend(y)
        dr = [[R(0)]*4 for _ in range(2)]
        for j,k in enumerate([i,2,3]):
            r = q.copy()
            r[j] += h
            b = residual(*r)
            for l in range(2):
                dr[l][k] = (b[l]-y[l])/h
        rows.extend(dr)
    return arb_mat(4,1,ys), arb_mat(rows)
center = [
    "0.03658657798795150505240335034825620976195930955113046024",
    "0.5596236493192757264203031768260406735967871653611030161",
    "0.3219267833970523277825837230784463963753684352484194036",
    "1.173968707201284195600074084951101679929873838343950850"
]

def analytic_bound(x):
    # Allow complex perturbations in every input by 1e-5.
    disc = box(R(10)**-5)
    for t in x[:2]:
        p = C(x[3])+disc
        rho = p/100000
        E = C(t,x[2]/4)+disc+disc/4
        assert E.real>Q(1,100) and rho.real>0 and (rho*rho).real>0
        a = E+(6*rho+rho**2-1)/16
        assert abs(a)>Q(1,100)
        r0,r1,(u,_,v,_) = connection(a,3*rho/4+rho**2/4,rho**2/4)
        assert abs(u)>half and abs(v)<100
        assert abs(r0)<100 and abs(r1)<100 and abs(r1-r0)>Q(1,100)
        print("Regular trace lower bound > 1/2, corner ratios bounded by 100")
    # |z^(3/4)u| > 1/4 at z=1/2, then integral <= 160.
    # Each analytic quotient is bounded by 100*(200+160+100) < 1e6.

def matrix_bound(A):
    return max(sum(abs(A[i,j]).abs_upper() for j in range(A.ncols()))
               for i in range(A.nrows()))

def certify():
    x = list(map(R, center))
    print("Precision",ctx.prec,"bits, series degree",N)
    analytic_bound(x)
    rad = R(10)**-30
    h = R(10)**-32
    y,G = value_and_diff(x,h)
    print("Residual norm",matrix_bound(y).str(8))
    assert matrix_bound(y)<Q(1,10**49)
    # Hessian entry bound 8e16 on the half polydisc. Include the
    # forward difference error and variation on the whole proof box.
    error = R(0,R(10)**-12)
    assert 8*10**16*(h+4*rad)<R(10)**-12
    J = arb_mat([[G[i,j]+error for j in range(4)] for i in range(4)])
    K = arb_mat([[G[i,j].mid() for j in range(4)] for i in range(4)]).inv()
    eye = arb_mat([[int(i==j) for j in range(4)] for i in range(4)])
    contraction = matrix_bound(eye-K*J)
    drift = matrix_bound(K*y)
    print("Derivative bound on the Newton map",contraction.str(8))
    print("Center displacement",drift.str(8))
    assert contraction<half and drift<rad/2
    p = x[3]+R(0,rad)
    print("L",(R(100000)/p).log().str(22))
    print("sigma",(x[2]+R(0,rad)).str(22))
    for i in (0,1):
        a,b = 2*i,2*i+1
        det = J[a,i]*J[b,2]-J[b,i]*J[a,2]
        slope = p*(J[a,i]*J[b,3]-J[b,i]*J[a,3])/det
        print("Real part", (x[i]+R(0,rad)).str(19),
              "det",det.str(7),"d sigma/dL",slope.str(10))
        assert abs(det)>Q(1,10**8)
        if i==0:
            assert Q(-36,1000)<slope<Q(-29,1000)
        else:
            assert Q(-26,1000)<slope<Q(-19,1000)
    print("All interval tests passed.")

if __name__=="__main__":
    certify()
