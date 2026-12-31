"""Exact comparison at B=1, J=3/2 on the five-spin grid."""
from sympy import Matrix, Rational, Symbol, gamma, prod, sqrt, simplify, expand, Poly
if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")
J = Rational(3,2)
X = Symbol("X")


def square_polynomial(j,lam):
    a = 2*j+1
    b = a-Rational(lam,2)

    def sites(e):
        return [(l,k) for l in range(int(a))
                for k in (r+Rational(1,2) for r in range(int(b-Rational(1,2))))
                if abs(l-k)<=J<=l+k and (l+k-J)%2==e]

    def weight(l,k):
        args = [l+k-J,l+k+J+1,J+l-k,J-l+k]
        return 4*prod(gamma((r+2)/2)/gamma((r+1)/2) for r in args)

    def entry(p,s):
        l,k = p
        L,K = s
        if k==K and abs(l-L)==1:
            t = max(l,L)
            link = sqrt((a*a-t*t)*t*t/(4*t*t-1))
        elif l==L and abs(k-K)==1:
            t = max(k,K)
            link = -sqrt(b*b-t*t)/2
        else:
            return 0
        return simplify(2*link*sqrt(weight(*p)*weight(*s)))

    P,S = sites(0),sites(1)
    A = Matrix([[entry(p,s) for s in S] for p in P])
    f = Poly(expand((A.T*A).charpoly(X).as_expr()),X)
    print("j",j,"lambda",lam,"P",P,"S",S)
    print("A =",A,"\npolynomial =",f.as_expr())
    assert f.degree()==len(S)
    return f


if __name__=="__main__":
    f = square_polynomial(Rational(1),1)
    g = square_polynomial(J,3)
    assert f.as_expr()==X**2-720*X+37120
    assert g.as_expr()==X**3-1784*X**2+416016*X-26127360
    for poly,points in [(f,[0,64,625,676]),(g,[121,131,144,1600])]:
        vals = [poly.eval(p) for p in points]
        print("Values at",points,":",vals)
        assert sum(1 for a,b in zip(vals,vals[1:]) if a*b<0)==poly.degree()
    print("PASS. The first positive level increases and the second decreases.")
