"""Optional algebra checks of the profile and triangle identities in harmonic.tex."""
from sympy import symbols, cancel, diff, expand, together, fraction, Poly

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def zero(expression):
    assert cancel(expression)==0


p, k, Y, r, d, l, z, root = symbols('p k Y r d l z root')
# Logarithmic derivative of the transform B in Section 3.
Bp_over_B = -1/(2*p)+Y/p**2+k/(p-1)-(k+1)/(p+1)
zero((1-p**2)*Bp_over_B+2*k+1-3*p/2+1/(2*p)+Y*(1-p**(-2)))
print("PASS. Laplace equation.")

s = 1-d**2-l**2
mu, h = 1-r, 1+r
ab = s**2-4*d**2*l**2
C = h*s+2*mu*d
R2 = C*C-4*r*ab
D = z*s+2*d
Q2 = D**2-4*(1-z**2)*d**2*(1-l**2)
P = 4*(1-z**2)*d**2*(z*s+2*d*l**2)
zero(R2-h*h*Q2.subs(z,mu/h))
# Here root stands for R. Differentiate the logarithm and the rational term.
Rprime = diff(R2,r)/(2*root)
slope = 2*r*((diff(C,r)+Rprime)/(C+root)+2*d/root+2*mu*d*Rprime/root**2)
want = 1-D.subs(z,mu/h)*h/root+P.subs(z,mu/h)*(h/root)**3
num,den = fraction(together(slope-want))
assert Poly(num,root).rem(Poly(root**2-R2,root)).is_zero
print("PASS. Differentiation of the extra term and rescaling of the square root.")

M = z*(d*s+2*d+z*(1-l*l+d*d))/2
N = l*D/2
check = (diff(M,d)+diff(N,l)-D)*Q2-(M*diff(Q2,d)+N*diff(Q2,l))/2+P
assert expand(check)==0
zero(N.subs(l,0))
zero(Q2.subs(d,0)-(z*s.subs(d,0))**2)
zero((M-z**2*s/2).subs(d,0))
zero((Q2-(s+2*z*d)**2).subs(d,1-l))
zero((M+N-(1+z)*(s+2*z*d)/2).subs(d,1-l))
print("PASS. Divergence identity and the three boundary fluxes.")
