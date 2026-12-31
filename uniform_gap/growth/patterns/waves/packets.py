"""Floating controls of two spectral moments on both ends.
Requires NumPy and SciPy. No spin matrices or fit parameters.
For the test sin(pi*(y-Y)/W)^6 the radial transform is integrated
analytically, while the operator norm uses direct physical quadrature.
"""
import numpy as np
from math import comb
from scipy.special import roots_legendre,loggamma

Y,W=1.15,3.5
MASS=W*comb(12,6)/4096

def nodes(n,length):
    x,w=roots_legendre(n)
    return length*(1+x)/2, length*w/2


def direct(side,m,n,k,d):
    x,weight=nodes(128,W)
    t,angle=nodes(128,np.pi)
    y=x[:,None]+Y
    t=t[None,:]
    u=np.exp(-y)/2
    if side=="L":
        V=np.sinh(y)*np.sin(t)/2*((1-4*m*m)/(np.cosh(y)-np.cos(t))**2+
                                  (4*n*n-1)/(np.cosh(y)+np.cos(t))**2)
    else:
        V=-u*np.sin(t)*(2*k+u*np.cos(t))/2
    arg=(x[:,None]*np.pi/W)
    h=np.sin(arg)**6
    if d==0:
        out=V*h/np.sqrt(np.pi)
    else:
        hp=6*np.pi/W*np.sin(arg)**5*np.cos(arg)
        out=np.sqrt(2/np.pi)*(2*d*hp*np.cos(d*t)+V*h*np.sin(d*t))
    return weight@(out**2)@angle/MASS


def phase(nu,side,m,n,k):
    def lg(z):
        if side=="L":
            return (-z*np.log(2)+loggamma(1+z)-loggamma((1+z+m+n)/2)
                    -loggamma((1+z+m-n)/2))
        return z*np.log(2)+loggamma(1+z)-loggamma((1+z+k)/2)
    s=1 if side=="L" else -1
    # Coefficient in the real ordinary product before the parity projection.
    return 1j*np.exp(1j*s*(lg(nu)-lg(-nu)).imag)


def coefficients(nu,side,m,n,k,N):
    s=1 if side=="L" else -1
    def A(l):
        if side=="L":
            return l*((m*m-.25)+(-1)**l*(n*n-.25))
        return k/8 if l==1 else (1/64 if l==2 else 0.)
    v=[np.ones_like(nu)]
    for j in range(1,N+1):
        v.append(sum(A(l)*v[j-l] for l in range(1,j+1))/(j*(j-s*nu)))
    return v

def spectral(side,m,n,k,d,channels,degree,order,upper,*,start=Y):
    p,weight=nodes(order,upper)
    s=1 if side=="L" else -1
    # Real waves at negative energy differ by component signs.
    # d_sigma/(pi*r) becomes 2*d_p/pi after folding the energy axis.
    weight*=2/np.pi
    rad=[]
    for j in range(degree+1):
        z=s*1j*p-j
        y=np.expm1(z*W)*np.exp(z*start)
        rad.append(y*sum((-1)**h*comb(6,h+3)/(64*(z+2j*np.pi*h/W))
                         for h in range(-3,4)))
    total=np.zeros(2)
    for i in range(channels):
        r=i+(1 if n==int(n) else .5)
        nu=r+1j*p
        a=coefficients(nu,side,m,n,k,degree)
        b=coefficients(-nu,side,m,n,k,degree)
        result=np.zeros_like(nu)
        for j in range(degree+1):
            for l in range(degree+1-j):
                wave=r+s*(l-j)
                if abs(wave)==d:
                    result+=(1 if wave>=0 else -1)*a[j]*b[l].conj()*rad[j+l]
        result*=phase(nu,side,m,n,k)
        amp=s*result.imag if d else np.sqrt(2)*result.real
        v=weight*amp**2/MASS
        total+=[np.sum(v),np.sum((2*r*p)**2*v)]
    return total


if __name__=="__main__":
    print("Floating checks only. I0 is the mass fraction outside the kernel.")
    print("I2 is the second moment divided by the full mass.")
    settings=[(6,14,210,40),(12,25,460,60),(18,35,720,80)]
    print("Truncations (channels, degree, nodes, upper momentum)",settings)
    for case in [("L",1,2,1,2),("L",2,.5,1.5,1.5),("R",1,2,1,2),
                 ("R",1,1.5,-.5,.5),("L",1,2,1,0),("R",1,2,1,0)]:
        side,m,n,k,d=case
        direct2=direct(*case)
        print(side,"m,n,k",m,n,k,"source sine" if d else "adjoint mean",d,
              "physical second moment",format(direct2,".12f"))
        for opts in settings:
            s0,s2=spectral(*case,*opts)
            print("   I0 %.12f   I2 %.12f   I2 - physical %+.3e"%(s0,s2,s2-direct2))
        if d:
            assert abs(s0-1)<1.e-7
        else:
            assert 0<s0<1
        assert abs(s2-direct2)<1.e-7
