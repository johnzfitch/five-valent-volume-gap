"""Symbolic identities and exact bounds for slope.tex. Independent of Arb."""

import sympy as sy


def same(name, lhs, rhs):
    diff = sy.cancel(lhs - rhs)
    if diff != 0:
        raise ArithmeticError((name, diff))
    print(name)


print("SymPy", sy.__version__)
V, E, T, U, delta = sy.symbols("V E T U delta")
dstar = T + (1 - V)*U
jstar = (1 - V)*U + dstar*E**2/V
same("determinant", jstar*(dstar*E**2/V + T - delta)
     - dstar**2*(V + E**2)*E**2/V**2, T*(1 - V)*U - jstar*delta)
same("diagonal majorant", jstar.subs(E, (1-V)/2),
     (1-V)*((1+V)**2*U+(1-V)*T)/(4*V))

A = sy.symbols("A")
same("exact diagonal including the retained square",
     jstar.subs(E**2, ((1-V)**2-(A-V)**2)/4)*4*V/(1-V),
     (1+V)**2*U+(1-V)*T-(A-V)**2*dstar/(1-V))
same("tangent inequality remainder",
     (A-V)**2/(1-V)-(20*A-19*V-1)/100,
     (10*(A-V)-(1-V))**2/(100*(1-V)))

i, ht = sy.symbols("i ht")
A1 = lambda i:(1+i*(i+1)*ht)/(2*i+1)
same("first-step product",
     (1-A1(i))/(1+A1(i)),i*(2-(i+1)*ht)/((i+1)*(2+i*ht)))
same("increment of the first-step charge", (i+2)*A1(i+1)-i*A1(i),
     2*(i+1)/((2*i+1)*(2*i+3))+(i+1)*ht*(sy.Rational(3,2)
     -1/(2*(2*i+1)*(2*i+3))))
dd, qq = sy.symbols("dd qq")
rr = (1-dd)/(1+dd)
same("geometric tail",rr/(1-rr)*(2*dd+(dd/qq)**2*(28+3/(1-rr))),
     (1-dd)*(1+(56*dd+3*(1+dd))/(4*qq**2)))
same("Cauchy tail squared", rr**2/(1-rr**2), (1-dd)**2/(4*dd))

n, x, z = sy.symbols("n x z")
w = x**2*z**4
a = n*x
k, u, s = 1/n, 1/a, 1/(n*w)
B = s-k
t = u+1


def first(t):
    i = t-k
    return 1-i*(2*B+1-i)/(s*(2*t-1))


same("horizontal ratio", first(t)/x,
     (z**4*(1+a)+2-n-w*(1-n))/(2+a))
same("vertical lower bound squared", (1-((B-sy.Rational(1,2))/s)**2)/x**2,
     z**4*(2+n-(1+n/2)**2*w))
same("slope contribution", (first(t)-first(u))/2+1/(2*s),
     n*x**2*((3-a*a/2)*z**4-2+n+w*(1-n))/(4-a*a))

b, e = sy.symbols("b e")
same("Q rationalization", (b**(-7)-1)/(1-b**4),
     sum(b**j for j in range(7))/((1+b)*(1+b*b)*b**7))
same("Q second term", (1-e**3)/(1-e**4), (1+e+e**2)/((1+e)*(1+e**2)))
same("L rationalization", ((1-n*w)/(1-n)-1)/n, (1-w)/(1-n))
same("tail product",
     (1-first(t))/(1+first(t)),
     (t-k)*(2*B+1-(t-k))/((t+k-1)*(2*s+t-k)))

l, d, dm, h = sy.symbols("l d dm h")
same("first weight difference",
     (l/(1-(h*h-1)*d)-l/h/(1-(h*h-1)*dm))/(h*h-1),
     l/((1-(h*h-1)*d)*h)*(1/(1+h)-(dm-d)/(1-(h*h-1)*dm)))
v, g, Q, C = sy.symbols("v g Q C")
a, H = n*x, 1+n*x
V, Vm = x*v, x*v-n*x*x*g
P = v*(Q*(v-n)-2)-(1-a)*g*(1+n*Q*(1+2*V-a*x*g)/2)
K, W = Q*H, C*Q*H
same("second weight difference", (C*H/x*V*(1+n*Q*(1+V)/2)
     - C*(1-a)/x*Vm*(1+n*Q*(1+Vm)/2))/(n*x), W*v*v-C*P)

J, L, W, R = sy.symbols("J L W R")
F = L+x*J
T0, U0 = F+(1+V)*W*v/2, J/(v-n*d)+W*v/2
D = (1+V)**2*J+(1-V)*(v-n*d)*F+W*(1+V)*v*(v-n*d)
I, S = (v-n*d)*F+(1-V)*J, v*v*(1+V)
same("cleared polynomial", (v-n*d)*(4*v*T0*U0-
     (W*v*v-R)*((1+V)**2*U0+(1-V)*T0)), R*D+4*v*F*J+W*S*I)

same("retained square multiplier", (v-n*d)*(T0+(1-V)*U0), I+W*v*(v-n*d))
v0, p, dp, G, K, t = sy.symbols("v0 p dp G K t")
V0, vm = x*v0, v0-n*d
D0 = (1+V0)**2*J+(1-V0)*vm*F+(1+V0)*W*v0*vm
D1 = 2*x*(1+V0)*J+(1-2*V0+a*d)*F+W*(x*v0*vm+(1+V0)*(v0+vm))
M = x*(v0+vm)+(1+V0)
D2 = -x*L+W*M
I0 = vm*F+(1-V0)*J
S0, S1, S2 = v0*v0*(1+V0), v0*(2+3*V0), 1+3*V0
same("Taylor expansion of D", D.subs(v,v0+t), D0+t*D1+t**2*D2+t**3*W*x)
same("Taylor expansion of I", I.subs(v,v0+t), I0+t*L)
same("Taylor expansion of S", S.subs(v,v0+t), S0+t*S1+t**2*S2+t**3*x)
r = C*p-G
N = ((r+C*dp*t+C*Q*t*t)*D+4*v*F*J+W*S*I).subs(v,v0+t)
poly = sy.Poly(N.subs(W,C*K), t)
expressions = [
    r*D0+4*v0*F*J+W*S0*I0,
    r*D1+C*dp*D0+4*F*J+W*(S1*I0+S0*L),
    G*x*L+C*(p*D2-G*K*M+dp*D1+Q*D0+K*(S2*I0+S1*L)),
    C*(r*K*x+dp*D2+Q*D1+K*(x*I0+S2*L)),
    C*C*K*(dp*x+Q*M)+C*(K-Q)*x*L,
    C*Q*W*x,
]
for j, term in enumerate(expressions):
    same(f"polynomial coefficient {j}", poly.nth(j), term.subs(W,C*K))
if poly.degree()!=5:
    raise ArithmeticError(poly.degree())
# Rational bounds rounded outwards. Pi < 22/7 is more than sufficient.
from fractions import Fraction as Rat
pi = Rat(22,7)
assert pi*pi/12 < Rat(83,100)
assert pi*pi/12 < Rat(91,100)**2
assert 3**3*21 > Rat(37,10)**4 and 2**3*92 > Rat(37,10)**4
assert (16/(3*pi))**4*(Rat(21,4)**2/6)/4 > Rat(173,100)**4
assert (4/pi)**2*(Rat(33,4)**2/12) > Rat(173,100)**4
w0 = Rat(37,10)
a0 = Rat(83,100)*Rat(102,100)+Rat(1,4)/w0
assert Rat(101,100)**2 >= Rat(102,100) and Rat(521,1000)**2 > 1/w0
b0 = Rat(91,100)*(Rat(101,100)+Rat(521,1000))
assert a0**3*b0**2 < (Rat(64,100)*Rat(173,100))**4
assert (4*Rat(998,1000))**2*Rat(153,100)>Rat(493,100)**2
assert 2*(997**2-1)*1000>=495*(2*997+4)**2
assert Rat(495,1000)-Rat(2,9)-Rat(1,997)>Rat(27,100)
assert 1/Rat(27,100)+1/Rat(99,100)<5
h0, p0 = Rat(198,100), Rat(153,100)
assert (8+2*h0-p0)*(4+6*h0-p0)>72*h0 and 24*h0-16-8*p0>0
assert 4**4*108*579**4 < 5**5*1000**4
assert 4**4*108*579**4 < 5**5*999**4
print("Rational thresholds and finite-spin constants")
print("PASS")
