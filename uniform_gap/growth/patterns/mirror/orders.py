"""The exact coefficients e_n(E) and F_n(w)/w for common spin one, from the recursion in the proof of Theorem 1.2.

Exact arithmetic with SymPy: no fit, and no eigenvalue of a finite matrix goes in. About ten seconds.
coeffs(n, x, y, q) needs a pairing in which both differences inside the pairs are integral, and q = |z|.
"""
import sympy as s
from functools import lru_cache

v,t,E=s.symbols('v t E')
rat=s.cancel

def even(f):
    # Convert an even rational function of v to E=-v^2.
    a,b=rat(f).as_numer_denom()
    def convert(g):
        p=s.Poly(g,v)
        assert all(i%2==0 for (i,),c in p.terms())
        return sum(c*(-E)**(i//2) for (i,),c in p.terms())
    return s.factor(convert(a)/convert(b))

def coeffs(n,x=0,y=0,q=0):
    # Take x, y, q in a pairing with integral within-pair differences.
    S=s.Rational(x*x+y*y,4)
    h=x*x*y*y
    rho=s.Rational(q*q,4)
    a=[-t*t]
    b=[(t+q)*(t+q+2)]
    # Taylor expand c_r at r=k+1/2, sum the two directions by parity.
    m2,n2=s.Rational((x+y)**2,4),s.Rational((x-y)**2,4)
    r=s.symbols('r')
    root=s.series(s.sqrt((1-m2*r)*(1-n2*r)),r,0,n+2).removeO()
    def one_link(i):
        if i<0: return 0
        diag=(1 if i==0 else 0)-S/2**(2*i-2) if i>0 else 1
        return diag-sum(root.coeff(r,p)*s.binomial(1-2*p,j)/2**j
                       *s.binomial(t,2*i-2*p-j).expand(func=True)
                       for p in range(i+1) for j in range(2*i-2*p+1))
    for i in range(1,n+1):
        a.append(s.expand(2*one_link(i+1)-one_link(i)/2))
        term=lambda z:a[i].subs(t,z)-a[i-1]/4
        b.append(s.expand(-(1+q)*term(t+2)/2-(1-q)*term(t)/2-rho*a[i-1]
                          -((4*rho-2)/4+4*rho*S if i==1 else 0)))
    @lru_cache(None)
    def A(i,p):return a[i].subs(t,v+2*p)
    @lru_cache(None)
    def B(i,p):return b[i].subs(t,v+2*p)
    # Laurent powers k^(v+2p). The lower solution is normalized by P_j(0)=0
    # on the polynomial multiplying f. A power above the center determines a
    # pair of coefficients, by evaluation at v and -v.
    f={0:s.Integer(1)}
    for p in range(-1,-n-1,-1):
        f[p]=rat(sum(A(i,p+i)*f[p+i] for i in range(1,1-p))/(4*p*(v+p)))
    def X(u,p):return u.get(p-1,0)-u.get(p,s.Integer(0))/4
    basis=[f]
    z={p:rat(sum(A(i,p+i)*X(f,p+i) for i in range(2-p))+v*v*X(f,p))
       for p in range(1, -n, -1)}
    zbase=[{},z]
    for j in range(1,n+1):
        basis.append({p:rat(X(basis[-1],p)) for p in range(j-n,j+1)})
        if j>1:zbase.append({p:rat(X(zbase[-1],p)) for p in range(j-n,j+1)})
    lower=[f]
    ev=[-v*v]
    for j in range(1,n+1):
        wave={p:0 for p in range(j-n,j+1)}
        for p in range(j,-1,-1):
            rhs=sum(B(i,p+i-1)*lower[-1][p+i-1] for i in range(j-p+1))
            rhs+=sum(A(i,p+i)*wave[p+i] for i in range(1,j-p+1))
            rhs-=sum(ev[i]*lower[j-i].get(p,0) for i in range(1,j))
            if p==0:
                e=rat(rhs)
                assert rat(e-e.subs(v,-v))==0
                ev.append(e)
            else:
                rem=rat(rhs/(4*p*(v+p))-wave[p])
                bb=rat((rem.subs(v,-v)-rem)/(8*v))
                aa=rat(rem+4*(v+1)*bb)
                for i in range(j-n,p+1):
                    wave[i]=rat(wave[i]+aa*basis[p][i]+bb*zbase[p][i])
        lower.append(wave)
    energies=list(map(even,ev))

    # Upper differential antidifferences. Each entry of U is a dictionary
    # from the inverse power of the squared radius to a polynomial in t.
    def poly(f):return s.Poly(f,t,domain=s.QQ.frac_field(E))
    def shift(p,c):return p.shift(c)
    a,b=list(map(poly,a)),list(map(poly,b))
    exc=poly(t*t+E)
    zero=poly(0)
    U=[{0:poly(1)}]
    for j in range(1,n+1):
        res=[zero]*(j+1)
        for k in range(1,j+1):
            for i,R in U[j-k].items():
                res[k+i]+=shift(a[k],-2*i)*R
                res[k+i-1]+=shift(b[k],-2*i)*R
                res[i]-=poly(energies[k])*R
        p={}
        for i in range(j,0,-1):
            block=shift(a[0],-2*i)-poly(E)
            inv=poly(-(t+i)/(4*i*(E+i*i)))
            p[i]=(-res[i]*inv).rem(exc)
            rem=res[i]+block*p[i]
            assert rem.rem(exc).is_zero
            res[i-1]+=shift(rem.exquo(exc),2)*b[0]+shift(b[0],-2*i)*p[i]
        assert res[0].rem(exc).is_zero
        g=res[0].exquo(exc)
        p[0]=zero
        while not g.is_zero:
            d=g.degree()+1
            part=poly(g.LC()*t**d/(2*d))
            p[0]+=part
            g+=shift(part,-2)-part
        U.append(p)
    # The upper central coefficient on the regular-end Frobenius wave.
    peak=[s.Integer(1)]
    for i in range(1,n+1):
        peak.append(rat(peak[-1]*B(0,i-1)/(4*i*(v+i))))
    def evalR(p,z):return p.as_expr().subs(t,z)
    upper=[rat(sum(evalR(P,v+2*i)*peak[i] for i,P in p.items()).subs(E,-v*v))
           for p in U]
    def logcoef(u):
        ans=[0]
        for j in range(1,len(u)):
            ans.append(rat(u[j]-sum(i*ans[i]*u[j-i] for i in range(1,j))/s.Integer(j)))
        return ans
    ls=logcoef([p[0] for p in lower])
    us=logcoef(upper)
    phase=[0]
    for j in range(1,n+1):
        d=us[j]-ls[j]
        phase.append(even((d-d.subs(v,-v))/(2*v)))
    return energies,phase

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    for args in ((3,0,0,0),(2,2,4,6),(2,6,2,4),(2,4,6,2),(2,1,3,2)):
        print("x,y,|z| =",args[1:],flush=True)
        result=coeffs(*args)
        for name,items in zip(("e","F/w"),result):
            for i,f in enumerate(items[1:],1):
                print(name,i,f,flush=True)
        if args[1:]==(2,4,6): base=result
        if args[1:] in ((6,2,4),(4,6,2)):assert result==base
    print("The results for (2,4,6), (6,2,4) and (4,6,2) are equal.")
