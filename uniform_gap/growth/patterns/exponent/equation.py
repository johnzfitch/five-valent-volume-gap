"""The equation in the exponent, solved in exact arithmetic.

Needs SymPy. About fifteen seconds. Nothing from a finite matrix, a differential operator or a fit goes in.

1. The series e_n, F_n/w and D_n through order 4 from the two equations of Theorem 1.1, the values at E = 0 from
   Theorem 1.2, and the comparison with the operators of the paper on the mirror image (../mirror/orders.py), order 3.
2. Poles through order 5, and the first residue at -1, -9 and -25 against Theorem 1.3.
3. The coefficients of w^4 from the product formula, through order 60: their growth.
"""
import sys
from fractions import Fraction
from pathlib import Path

import sympy as sy

sys.dont_write_bytecode = True

s,E,v=sy.symbols('s E v')
K=sy.QQ.frac_field(E)
def poly(a):
    return sy.Poly(a,s,domain=K)

def operator(n,N,T):
    return T[n]*N.shift(1)-T[0]*N

def solve(n,Y,T,H):
    # T_n N_n(s+1)-T_0 N_n(s) = Y + e_n H_n. Keep two columns
    # for the particular and homogeneous dependence on the unknown number.
    def reduce_column(F):
        N=poly(0)
        for j in range(2*n-1,-1,-1):
            p=poly(s**j*F.nth(j+1)/(4*(j-2*n)))
            N+=p
            F-=operator(n,p,T)
        assert F.degree()<=0
        return N,F.nth(0)
    a,b=reduce_column(Y)
    c,d=reduce_column(H[n])
    e=sy.factor(-b/d)
    N=a+poly(e)*c
    assert (operator(n,N,T)-Y-poly(e)*H[n]).is_zero
    return N,e

def all_orders(n):
    T=[poly(4*(s-i)**2+E) for i in range(n+1)]
    H=[poly(1)]
    N=[poly(1)]
    en=[E]
    for j in range(1,n+1):
        H.append(H[-1]*T[j])
        p=N[-1]
        Y=(poly(s*s)*T[j-1]*T[j]*p.shift(1)
           -poly(4*s*s*(2*s*s-2*s+1))*T[j]*p
           +poly(16*s*s*(s-1)**4)*p.shift(-1))
        for i in range(1,j):
            Y+=poly(en[i])*H[j].exquo(H[j-i])*N[j-i]
        a,b=solve(j,Y,T,H)
        N.append(a)
        en.append(b)
    # Compute V in the same denominator. V=R - eps * 4s^2(s-1)^2 V(s-1)/T1
    # plus eps*s^2*V from the preceding order.
    U=[poly(1)]
    for j in range(1,n+1):
        p=U[-1]
        U.append(N[j]+poly(s*s)*T[j]*p-poly(4*s*s*(s-1)**2)*p.shift(-1))
    # Derivative at 1 of half log R
    D=[0]
    base=[sy.cancel(p.eval(1)/h.eval(1)) for p,h in zip(N,H)]
    for i in range(1,n+1):
        z=N[i].diff().eval(1)/H[i].eval(1)-base[i]*H[i].diff().eval(1)/H[i].eval(1)
        D.append(sy.factor(z/2-sum(base[j]*D[i-j] for j in range(1,i))))
    # Imaginary argument at -iw/2 converted to F/w.
    def at(p):
        return p.as_expr().subs(s,-v/2).subs(E,-v*v)
    def log_series(nums):
        x=[sy.cancel(at(p)/at(h)) for p,h in zip(nums,H)]
        l=[0]
        for j in range(1,n+1):
            l.append(sy.cancel(x[j]-sum(i*l[i]*x[j-i] for i in range(1,j))/sy.Integer(j)))
        return l
    a,b=log_series(N),log_series(U)
    phase=[0]
    for i in range(1,n+1):
        # 1-eps*s^2 has zero argument here
        L=a[i]+b[i]-sy.bernoulli(2*i+1,-v/2)/(i*(2*i+1))
        g=sy.cancel((L-L.subs(v,-v))/(2*v))
        def even(f):
            p=sy.Poly(f,v)
            assert all(j%2==0 for (j,),a in p.terms())
            return sum(a*(-E)**(j//2) for (j,),a in p.terms())
        num,den=g.as_numer_denom()
        phase.append(sy.factor(even(num)/even(den)))
    return en,phase,D

def quartic(n):
    # h_i and its first derivative as polynomials modulo epsilon^(n+1).
    F=Fraction
    vals=[F(0)]*(n+1)
    num=[F(0)]*(n+1)
    der=num.copy()
    num[1]=F(1,4)
    for i in range(1,n+1):
        for j in range(1,n+1):
            num[j]+=i*i*num[j-1]
            der[j]+=i*i*der[j-1]+2*i*num[j-1]
            vals[j]+=(der[j]/i**2-2*num[j]/i**3)/8
        der=[F(0)]+[-(i*i*y+2*i*x) for x,y in zip(num[:-1],der[:-1])]
        num=[F(0)]+[-i*i*x for x in num[:-1]]
    return vals

def exact_residue(d):
    s=-sy.Rational(d,2)
    x=sy.prod(-16*(s+i)**4*(s+i+1)**2 for i in range(d))
    return x/(2*sy.prod((4*i*(i-d))**2 for i in range(1,d)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    a, b, d = all_orders(5)
    w4 = quartic(60)
    print("1. The series from the equation in the exponent")
    for j in range(1, 5):
        print("   e", j, a[j])
        print("   F/w", j, b[j])
        print("   D", j, d[j])
    for j in range(1, 6):
        assert a[j].subs(E, 0) == sy.diff(a[j], E).subs(E, 0) == 0
        assert sy.diff(a[j], E, 2).subs(E, 0) == (-sy.Rational(1, 2) if j == 1 else 0)
        assert b[j].subs(E, 0) == sy.bernoulli(2*j)/(2*j)
        assert d[j].subs(E, 0) == sy.diff(d[j], E).subs(E, 0) == 0
        assert sy.diff(d[j], E, 2).subs(E, 0)/2 == sy.Rational(w4[j].numerator, w4[j].denominator)
    print("   Theorem 1.2 holds through order 5.")
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"mirror"))
    import orders
    e, F = orders.coeffs(3, 0, 0, 0)
    assert all(sy.cancel(a[j]-e[j].subs(orders.E, E)) == 0 == sy.cancel(b[j]-F[j].subs(orders.E, E)) for j in (1, 2, 3))
    print("   e_n and F_n/w agree with ../mirror/orders.py for n = 1, 2, 3.")
    print("2. Poles in E with their orders")
    for j in range(1, 6):
        row = []
        for name, f in (("e", a[j]), ("F/w", b[j]), ("D", d[j])):
            roots = sy.roots(sy.Poly(sy.fraction(sy.cancel(f))[1], E).as_expr(), E)
            assert set(roots) <= set(-i*i for i in range(1, j+1, 2))
            row.append(f"{name}: "+", ".join(f"{k} (order {m})" for k, m in sorted(roots.items(), reverse=True)))
        print(f"   n={j}  "+";  ".join(row))
        if j % 2:
            res = sy.cancel(a[j]*(E+j*j)).subs(E, -j*j)
            assert res == exact_residue(j) < 0
            print(f"        residue of e_{j} at {-j*j}: {res}, as in the theorem")
    print("3. Coefficients of w^4 in D_n")
    print("   "+", ".join(str(x) for x in w4[1:9]))
    print("   quotient of neighbours, divided by -(2n)(2n-1)/(4 pi^2):",
          ", ".join(f"n={n}: {float(w4[n]/w4[n-1])/(-(2*n)*(2*n-1)/(4*float(sy.pi)**2)):.4f}" for n in (5, 10, 20, 30, 40, 50, 60)))
