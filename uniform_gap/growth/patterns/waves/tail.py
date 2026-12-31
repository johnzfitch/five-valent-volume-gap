"""Recover the end deficit from the mass outside the zero space.
Uses only the direct standing-wave computation in packets.py for the
observations. The d and A are the first term of the potential. Floating.
"""
from pathlib import Path
import numpy as np
from scipy.special import roots_legendre
from runpy import run_path

p = run_path(str(Path(__file__).with_name("packets.py")))
spectral = p["spectral"]
W, mass = p["W"], p["MASS"]


def moments(d):
    # Integrate the kernel min(x,t) by splitting along x=t.
    x,w = roots_legendre(96)
    x,w = (x+1)/2,w/2
    def v(t):
        return np.exp(-d*t)*np.sin(t*np.pi/W)**6
    u = W*np.dot(w,v(W*x))
    t = W*x
    inner = t**2*(v(t[:,None]*x[None,:])@(x*w))
    return u*u, 2*W*np.dot(w,v(t)*inner)


if __name__=="__main__":
    log, g = np.log(2.), np.euler_gamma
    rows = [(("L",1,2,1,0),1,12,7/3-2*log),
            (("L",1,1,0,0),2,-12,5/6-2*log),
            (("R",1,2,1,0),1,-.5,g-4*log),
            (("R",1,1,0,0),2,-1/16,g-.5-4*log)]
    for case,d,A,M in rows:
        u2, v = moments(d)
        print("end, m, n, k", *case[:-1],"   d",d,"   A",A,
              "   mass formula %.12f"%M)
        print("      Y    observed I0       extracted mass    residual")
        for y in (2,4,6,8,10):
            v0,_=spectral(*case,10,22,1600,60,start=float(y))
            observed=y+(v-8*d*d*mass*np.exp(2*d*y)*v0/(A*A))/u2
            print("%7d %15.7e %20.12f %+.3e"%(y,v0,observed,observed-M))
        assert abs(observed-M)<0.00001
