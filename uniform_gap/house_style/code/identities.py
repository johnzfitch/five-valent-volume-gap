"""Supplementary exact checks for the two-parity paper.

Run with Python and SymPy, assertions on. These checks address selected
algebraic steps and the arithmetic combining the estimates. The inequalities
on the unbounded family of configurations are proved in the paper.
"""
from fractions import Fraction as F
import sympy as sp


def identity(name, lhs, rhs):
    residual = sp.cancel(sp.together(lhs - rhs))
    if residual != 0:
        raise AssertionError((name, sp.factor(residual)))
    print(name, "zero residual")


def representation():
    ell, k, p, t, J = sp.symbols("l k p t J")
    a, m = p + t + 1, t - p
    block = lambda z: (a*a - z*z) * (z*z - m*m) / (4*z)
    d = (ell*(ell+1) + p*(p+1) - t*(t+1)) / (2*ell*(ell+1))
    identity("trace recurrence", block(ell) + block(ell+1),
             (2*ell+1) * (p*(p+1) - d*d*ell*(ell+1)))
    u, diff = ell + k, ell - k
    r = u - J
    expected = r * (2*k-r+1)/(2*J+2)
    norm_ratio = (2*ell-r) * (2*u-r+1) / (2*k-r+1)
    half = sp.Rational(1, 2)
    for L, K in ((ell, k), (k, ell)):
        lhs = (4*ell*(J+1))**2/(4*ell**2) * expected**2 * norm_ratio/r
        rhs = (u-J)*(u+J+1)*((J+half)**2 - (diff-half)**2)
        # Exchange axes simultaneously in all factors.
        identity("grid squared link starting at " + str(L),
                 lhs.xreplace({ell: L, k: K}), rhs.xreplace({ell: L, k: K}))
    i = sp.symbols("i")
    identity("coefficient product after magnetic-label shift",
             (i*(2*ell-i)) * (i/r) / (2*ell-i), i**2/r)
    gamma_sq_ratio = ((t+1)/(t+half))**2 * (t+half/2) / (t+1+half/2)
    identity("gamma monotonicity", 1-gamma_sq_ratio, 1/((2*t+1)**2*(4*t+5)))


def multipliers():
    xm, xp, ym, yp, am, ap, bm, bp, bq = sp.symbols("xm xp ym yp am ap bm bp bq")
    D = 2*(xm+xp-ym-yp)
    X, Y = 2*(xp-xm), 2*(yp-ym)

    def twice(a, b, c, d):
        return 2*(xm*(a+c) - xp*(b+d) + ym*(d-a) + yp*(b-c))

    weight = twice(am, ap, bm, bp)
    identity("two arbitrary real multipliers", weight,
             (-(ap-am+bp-bm)*D-(am+ap+bm+bp)*X+(am+ap-bm-bp)*Y)/2)
    raised = twice(am+bq, ap+bq, bm+bq, bp+bq)
    identity("simultaneous shift of the two coefficients", raised-weight, -2*bq*X)
    wrong = twice(am+bq, ap+bq, bm, bp)
    assert sp.expand(wrong-weight+2*bq*X) != 0
    print("one-sided shift rejected")
    P, z, U = sp.symbols("P z U")
    V = U**2*(U**2-1)/(z*(z**2-1)) - z
    identity("tangent remainder", U**4/z**3-z-4*(U-z),
             (U-z)**2*((U/z)**2+2*U/z+3)/z)
    identity("square correction", 2*(z**2-U**2)+z*V, (z-U**2/z)**2+
             U**2*(U**2-z**2)/(z**2*(z**2-1)))
    identity("equality of shifted squares", (P+sp.S.Half)**2-(z+sp.S.Half)**2,
             P**2-z**2+P-z)
    D, X, Y, A, w, h, c, x, M = sp.symbols("D X Y A w h c x M")
    X2 = X-4*(A-x)
    for sign in (-1, 1):
        Q = h+sign*c
        R = A+c
        delta, eta = A-x, sign*(Q-w)
        r, s = x+sign*(w-h), x-sign*(w-h)
        Y2 = Y-4*(Q-w)
        profile = M+2*(A*A-x*x+w*w-Q*Q)-x*X+w*Y+X2/2
        a = 2*c/R**2
        dstar = 2*(1-a*r)
        cy = h*dstar+sign*a*r*s
        fbar = r-a*(r*r+1)
        original = dstar*profile+(fbar+s)*X+sign*(s-fbar)*Y
        target = (dstar*(M+X2/2)+4*(A-c)/R*((R-r)**2+2*r*delta)
                  +a*(r*s-1)*X2+(cy+sign*a)*Y2-4*a*(delta-eta))
        identity("middle quadratic, sign "+str(sign), original, target)
        if sign == -1:
            identity("corner coefficient", cy,
                     2*h*(A-c)**2/R**2+4*h*a*delta+a*s*(2*h-r))
        eps, a = sp.symbols("epsilon kappa")
        quad = lambda t: t-a*t*t
        cubic = lambda t: quad(t)*(1-eps*a*t)

        def form(Fn):
            lo, hi = Fn(r-1), Fn(r+1)
            return (1+(hi-lo)/2)*D + (s+(hi+lo)/2)*X + sign*(s-(hi+lo)/2)*Y

        d0 = 1-2*a*r
        e = A - c
        cut_r = sp.Symbol("r")
        def at_cut(expression):
            return expression.subs(D, profile).subs(
                {X: 4*delta, Y: 4*(Q-w), M: 0}).subs(
                x, A).subs(w, h+sign*(cut_r-A))/4

        # At this step alone the paper uses the centre value, not the
        # centred average. For a quadratic these differ by exactly a.
        tangent = at_cut(form(quad)+a*(X-sign*Y))
        trial = (1-a*cut_r)*e*R-cut_r*(2*A-cut_r)*(1-a*R)
        identity("trial multiplier on the cut, sign "+str(sign), tangent, trial)
        identity("correction if the exact average is retained, sign "+str(sign),
                 at_cut(form(quad))-trial, a*(R-cut_r))
        assert sp.cancel(at_cut(form(quad))-trial) != 0
        identity("forced zero, sign "+str(sign), trial.subs(cut_r, R), 0)
        identity("slope at the zero, sign "+str(sign),
                 sp.diff(trial, cut_r).subs(cut_r, R), 2*c-a*R**2)
        identity("square at the chosen slope, sign "+str(sign),
                 trial.subs(a, 2*c/R**2), e*(cut_r-R)**2/R)
        identity("cubic finite difference, sign "+str(sign),
                 form(cubic),
                 ((1-eps*a*r)*form(quad)+eps*a*a*(r*r+1)*D+
                  eps*a*((r*s-d0)*X+(r*s+d0)*sign*Y)))


def lines():
    z, w, P, Q, H, M, g, C = sp.symbols("z w P Q H M g C")
    vz, vw, R, c1 = sp.symbols("Vz Vw R c1")
    delta = M+2*P**2-2*Q**2
    D = delta-2*(z-w)*(z+w)+z*vz-w*vw
    alpha = (1-g)*(z+w)+H+C
    beta = H-z+w
    twice = g*D + (alpha+beta)*vz - (alpha-beta)*vw
    affine = g*(delta-2*(z-w)*(z+w))+((2-g)*w+2*H+C)*vz-((2-g)*z+C)*vw
    identity("affine upper line", twice, affine)
    l, y, D0 = z-P, w-Q, H+Q-P
    Fz, Fw = 2*(z**2-P**2)-P*vz, 2*(w**2-Q**2)-Q*vw
    base = affine.subs(C, -2*P+g*(P+Q))
    identity("initial segment", base, g*(M+Fw-Fz)+2*D0*vz+(2-g)*(y*vz-l*vw))
    bars = {vz:z-P**4/z**3, vw:w-Q**4/w**3}
    negative = 2*base.subs(bars).subs(g,sp.S.Half)
    identity("clipped case, first derivative", sp.diff(negative,w),
             4*w-Q+3*P-3*P**4/z**3-3*(3*l+Q)*(Q/w)**4)
    identity("clipped case, derivative on the wall", sp.diff(negative.subs(w,z-H),z),
             3*(2*l+D0)*((P/z)**4-(Q/(z-H))**4))
    U = w*((Q/w)**4-(P/z)**4)
    correction = affine.subs({g:R,C:-2*P+c1}) - affine.subs({g:0,C:-2*P})
    identity("last segment, combined signed errors", correction.subs(bars),
             R*delta+(-2*R*(z+w)+c1*(1-(P/z)**4))*(z-w)+(c1-R*z)*U)


def stopping():
    y, h, P, Q, T = sp.symbols("y h P Q T")
    for s in (1, -1):
        f = P**2/y-y
        g = s*(Q**2/(h+s*y)-(h+s*y))
        D = g*g-f*f
        G = 2*(P*P-Q*Q)+h*h+3*s*h*y+h*Q**4/(h+s*y)**3
        at_zero = {Q**2:(h+s*T)*(h+s*P**2/T)}
        identity("stopping factorization, sign "+str(s),
                 (g-f).subs(at_zero), h*(y-T)*(P**2/T-y)/(y*(h+s*y)))
        identity("stopping derivative, sign "+str(s), sp.diff(y*y*D,y), 2*y*G)
        identity("gain at the switch, sign "+str(s),
                 G.subs(y,T).subs(at_zero), h/(h+s*T)*(P**2/T-T)**2)
        if s == 1:
            identity("positive stopping profile", G, h*g*g/(h+y)+2*y*(f-g))
        else:
            identity("negative stopping profile", G,
                     2*(P**2-y**2)+g*g-y*((h-y)-Q**4/(h-y)**3))


def constants():
    # Fractions only. Bounds using pi use pi < 22/7.
    assert F(22,14)**3 < 4
    assert 2**3*4 <= 6**2
    assert 2*4*(6+2) == 64 and 48+8*F(22,7)/16 < 50
    e = F(1,16)
    assert (2-e)*F(5,9) >= 1 >= 16*e
    assert F(4,9)*e+F(5,96)*(2-e) > 2*e
    assert F(15,8)-8*e >= F(11,8) and F(11,8)*F(3,4)>1
    assert 192*4 == 3*256
    # The rational function below is convex. Test the two ends.
    for gamma in (F(1,16), F(1,2)):
        assert (150*gamma+12)**2/(4*gamma) <= 4000
        assert (8000*gamma+12)*3 <= 12036
    near = 50000
    assert 6000+12036+F(1+45*16,2) <= near
    assert 88000+5120 <= 2*near and 1024 <= 2*near
    assert near*200 <= 10**7
    assert 10**6*(F(16,3)+2) <= 10**7
    assert 10**7*5**2*20 <= 10**10
    assert F(441*200,10**6) <= F(1,10)
    assert F(2*350+1500,10**6)*5 <= F(12,1000)
    assert F(1,1)-F(1,8) >= F(8,10)
    assert (1-F(1,2048))/3-F(375,2048) > F(1,8)
    assert F(159,100)-(3-F(118,84))/2 < F(4,5)
    assert F(12,13)-F(1,48)-(1+F(1,48)**2)/24 > F(85,100)
    assert 6*100*512+200*64+500*8192 <= 5*10**6
    assert 42*100*512+200*64 <= 5*10**6
    assert 9*192*8*10**6*F(16,128) < 2*10**9
    assert 1024*5*10**6+2*10**9 <= 10**10
    assert F(99,20100*4200) >= F(1,10**6)
    # Both lower profiles have the same three elementary size bounds.
    base = F(1,10**8)
    assert F(6,10**7)/52 >= base and F(1,10**4)/2626 >= base
    assert (base/(2*F(2,10**10)))**2 >= 512
    assert F(1,1024*1313*4) >= F(2,10**10)
    product = F(5,10**13)
    assert F(2,10**10)/192 >= 2*product
    assert base/7000 >= 2*product
    assert F(1,10**9)/1920 >= product
    assert 2*10**10+64*near <= 25*10**9
    C = 5*10**22
    assert 25*10**9/product <= C
    assert 2*10**18 <= C
    assert 4*10**10*192*10**9 <= C
    assert 10**10*192*10**10 <= C
    # The positive square root is removed only after checking the sign.
    remaining = 2*10**12-50*192
    assert remaining > 0 and 64*C < remaining**2
    print("Final joining comparison", 64*C, "<", remaining**2)
    print("Selected numerical checks passed. Theorem bound 10^-12 for |8T|.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The checks require Python assertions.")
    print("SymPy", sp.__version__)
    representation()
    multipliers()
    lines()
    stopping()
    constants()

