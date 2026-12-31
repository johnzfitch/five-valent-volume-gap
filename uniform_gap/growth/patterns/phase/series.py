"""Finite Taylor coefficients from the three-difference recurrence.

mpmath arithmetic is for illustration. crossing.py is the interval proof.
At fixed nu coefficient n only uses the first n steps on either side.
Both the trace energy and the matching phase use the same coefficients.
"""
import mpmath as mp


def coefficients(nu, ds, degree):
    # The gauge removes t^2. Work first with E+t^2 and put it back below.
    a = nu/2
    tau = mp.fprod(ds)
    def diagonal(n):
        return tau/(4*(a+n)**2-1)
    def down(n):
        l = a+n
        q = (2*l-1)**2
        return -mp.fprod(q-d*d for d in ds)/(16*l*(l-1)*q)
    v, e = [{0:mp.mpf(1)}], [a*a]
    for m in range(1,degree+1):
        last = v[-1]
        def perturb(n):
            return (last.get(n-1,0)+diagonal(n)*last.get(n,0)
                    +down(n+1)*last.get(n+1,0))
        e.append(perturb(0))
        col = {}
        for n in range(-m,m+1):
            if n:
                b = perturb(n)-mp.fsum(e[i]*v[m-i].get(n,0) for i in range(1,m))
                col[n] = b/(a*a-(a+n)**2)
        v.append(col)
    if degree>=2:
        e[2] -= 1
    return e


def phase(r,p,ds):
    G = mp.loggamma
    s = mp.mpf(0)
    for sign in [-1,1]:
        x = 1+sign*r
        s += 2*G(max(x,1-x)+1j*p).imag
        for d in ds:
            x = (1+abs(d)+sign*r)/2
            s -= G(max(x,1-x)+1j*p/2).imag
    return s


def crossing(degree,guess):
    ds = list(map(mp.mpf,[.5,1.5,1.5]))
    def evaluate(L,r,p,delta):
        t,nu = mp.exp(-L)/4, r+1j*p
        e = coefficients(nu,ds,degree)
        def integral(z):
            return mp.fsum(b*t**j/j for j,b in enumerate(coefficients(z,ds,degree)) if j)
        shift = -2*mp.diff(integral,nu).imag if degree else 0
        return (L*p+phase(r,p,ds)+shift-mp.pi*(1-delta/2),
                4*mp.fsum(b*t**j for j,b in enumerate(e)).imag)
    def residual(L,p,q):
        a,s = evaluate(L,mp.mpf(".5"),p,0)
        b,t = evaluate(L,mp.mpf("1.5"),q,1)
        return a,b,s-t
    ans = tuple(mp.findroot(residual,guess,tol=mp.mpf("1e-45")))
    L,p,q = ans
    return ans,evaluate(L,mp.mpf(".5"),p,0)[1]


if __name__=="__main__":
    mp.mp.dps = 55
    guess = (11.35,.322,.107)
    print("Taylor truncations. These solve the truncated phase implicitly.")
    print("degree     L                                         sigma")
    for degree in range(6):
        guess,s = crossing(degree,guess)
        print(f"  {degree}       {mp.nstr(guess[0],38):41s} {mp.nstr(s,35)}")
