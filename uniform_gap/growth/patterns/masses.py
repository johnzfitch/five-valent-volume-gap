"""Independent floating checks of the mass formulas in three.tex.

Integrate in arcsin(sech(s)) and the angle y=pi-t. The equation,
not either explicit profile, advances the left solution.
"""
import numpy as np
from scipy.integrate import solve_ivp, cumulative_simpson, simpson
from scipy.special import roots_legendre


def left(m,h,N,cut):
    y = np.linspace(0,np.pi,N+1)
    dy = y[1]
    x = -np.cos(y)
    w = np.sin(y)
    g = np.sqrt(2/np.pi)*np.sin(y/2)
    def rhs(theta,F):
        u = np.sin(theta)
        b = np.cos(theta)
        q = (0.25-m*m)/(1-u*x)**2+h*(h+1)/(1+u*x)**2
        P = F[:-1]
        d = -b*cumulative_simpson(w*q*P,dx=dy,initial=0.)
        # (1 - ||P||^2)/sin(theta) using the difference of squares.
        mass = simpson((g-P)*(g+P),dx=dy)/u if u else -2*simpson(g*d,dx=dy)
        return np.r_[d,mass]
    sol=solve_ivp(rhs,(0,np.arcsin(1/np.cosh(cut))),np.r_[g,0.],
                  method="DOP853",rtol=4e-11,atol=2e-13)
    assert sol.success
    return sol.y[-1,-1],simpson(sol.y[:-1,-1]**2,dx=dy)


def right(N):
    # Direct angular average in the variables entering the index-zero
    # Laguerre expression. Integrate the regularized radial variable
    # analytically before taking the averages, no triangle or flux.
    r,w = roots_legendre(N)
    th = (1+r)*np.pi/4
    a = (2-r[:,None]**2-r[None,:]**2)/4
    d = (r[:,None]-r[None,:])/2
    # rate = (a + i q*d) * (1+v), with q=cot(t/2).
    avg = 0.
    for z,p in zip(th,w):
        lograte=np.log(np.hypot(a,d/np.tan(z))*2*np.sin(z)**2)
        avg+=p*np.sin(z)**2*(w @ lograte @ w)/4
    return np.log(2)-np.euler_gamma-avg


def harmonic(d):
    return sum(1/j for j in range(1,d+1))


if __name__ == "__main__":
    print("A_mh. Each column integrates down to s_cut. Last mass is the angular norm squared at cutoff.")
    print("m h    N=512 .04   N=1024 .02   N=2048 .01   last mass     formula")
    for m,h in [(0,0),(0,1),(0,2),(0,5),(1,1),(1,2),(1,4),(2,2),(2,4)]:
        vals = [left(m,h,512*i,.04/i) for i in (1,2,4)]
        expected=4*np.log(2)-2+harmonic(h-m)+harmonic(h+m)
        print(m,h, *(f"{v:12.8f}" for v,_ in vals),f"{vals[-1][1]:12.8f} {expected:12.8f}",flush=True)
    print("B_0. Untransformed angular average after radial integration")
    for N in (30,60,120,240):
        print(N,f"{right(N):.10f}")
    print("formula",f"{2-np.log(2)-np.euler_gamma:.10f}")
    print("difference A_00 - B_0",f"{5*np.log(2)-4+np.euler_gamma:.12f}")
