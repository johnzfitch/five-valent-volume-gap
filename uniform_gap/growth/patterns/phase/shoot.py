"""Floating checks of the ordinary equation and the phase. No matrix input."""
from math import pi, exp, log
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root, brentq
from scipy.special import loggamma, digamma

def terms(r, D):
    for sig in (-1, 1):
        yield 2, max(1+sig*r, -sig*r), 1
        for d in D:
            x = (1+d+sig*r)/2
            yield -1, max(x, 1-x), .5

def phase(r, p, D):
    return sum(a*loggamma(b+1j*c*p).imag for a,b,c in terms(r,D))

def length(r, D):
    return sum(a*c*digamma(b) for a,b,c in terms(r,D))

def small(r, L, D, j, delta):
    f = lambda p: L*p+phase(r,p,D)-pi*(j-delta/2)
    p = brentq(f,0,3)
    return np.array([((r+1j*p)**2/4).real, 2*r*p, p])

def transfer(L, par, E, tol, section):
    """Return the period transfer and two recessive Cauchy directions."""
    m,n,k = par
    rho = exp(-L)
    def coeff(w):
        z = np.cosh(w)
        return E+(2*k*rho*z+(rho*z)**2/2
                  +(4*m*m-1)/(2*np.sinh(w/2)**2)
                  -(4*n*n-1)/(z+1))/8
    def solve(fun, t0, t1, data):
        s = solve_ivp(fun,(t0,t1),np.array(data,complex),method="DOP853",
                      atol=tol*.1, rtol=tol)
        assert s.success, s.message
        return s.y[:,-1]
    def imag(t,y):
        a = coeff(section+1j*t)
        return [1j*y[2],1j*y[3],1j*a*y[0],1j*a*y[1]]
    def real(w,y):
        return [y[1],coeff(w)*y[0]]
    period = solve(imag,0,2*pi,[1.,0.,0.,1.]).reshape(2,2)
    t0 = 1e-5
    # Regular solution at zero, first analytic correction included.
    a = m+.5
    v0 = E+(2*k*rho+rho*rho/2-(4*m*m-1)/6-(4*n*n-1)/2)/8
    left = solve(real,t0,section,[1.,a/t0+v0*t0/(a+.5)])
    # At v=80 the error in the recessive slope is exponentially damped
    # by backward propagation through the forbidden region.
    end = 80.
    right = solve(real,L+log(4*end),section,[1.,-(end+k+1)/2])
    return period, left, right

def residual(y,r,L,par,tol,offset):
    """Real and imaginary parts of the trace condition and one null condition."""
    er,sigma,p = y
    nu = r+1j*p
    M,A,B = transfer(L,par,er+.25j*sigma,tol,max(1.45,L/2+offset))
    mu = np.exp(1j*pi*nu)
    trace = np.trace(M)-mu-1/mu
    def ratio(mult):
        v = np.array([M[0,1],mult-M[0,0]])
        wedge = lambda u: v[0]*u[1]-v[1]*u[0]
        return wedge(B)/wedge(A)
    z = ratio(mu)/ratio(1/mu)
    return np.array([trace.real, trace.imag, z.imag/abs(z)])

def solve_mode(r,L,par,delta,j=1,tol=2e-12,offset=0.,init=None):
    m,n,k = par
    if init is None:
        init = small(r,L,[m+n,abs(m-n),abs(k)],j,delta)
    ans = root(residual, init, args=(r,L,par,tol,offset),tol=2e-10,options={'eps':1e-11})
    if np.max(abs(ans.fun))>1e-8 or min(ans.x[1:])<=0:
        raise ValueError((ans.x,ans.fun))
    return ans.x

def correction(r,L,D,j,delta,tau):
    _,y,p = small(r,L,D,j,delta)
    a = r+1j*p
    d = sum(b*c*digamma(x+1j*c*p).real for b,x,c in terms(r,D))
    return exp(-L)*tau*((1/(a*a-1)).imag-2*r*(a/(a*a-1)**2).imag/(L+d))

if __name__ == "__main__":
    print("Ordinary equation solve. Floating exploration.")
    print("L  m  n  k   r     phase root     full level    actual shift    leading shift   difference")
    for L in [8.,10.,12.]:
        for m,n,k,r,delta in [(0,2,-2,1,0),(0,2,2,1,0),
                              (1,.5,1.5,.5,0),(1,.5,1.5,1.5,1)]:
            D = [m+n,abs(m-n),abs(k)]
            guess=small(r,L,D,1,delta)
            lead = correction(r,L,D,1,delta,k*(m*m-n*n))
            y = guess[1]
            # Start inside the local phase lobe, retaining the first correction
            # to both the period equation and the connection coefficients.
            nu = r + 1j*guess[2]
            dn = k*(m*m-n*n)*exp(-L)/(4*(nu*nu-1))
            dp = (lead-4*dn.imag)/(2*r)
            init = guess + [dn.real-guess[2]*dp/2,lead,dp]
            er,full,p = solve_mode(r,L,(m,n,k),delta,tol=3e-13,offset=.2,init=init)
            assert max(abs(init-[er,full,p]))<.001
            print(f"{L:2g} {m:2g} {n:3g} {k:4g} {r:3g} {y:14.10f} {full:14.10f} {full-y:14.6g} {lead:14.6g} {full-y-lead:12.3g}",flush=True)
