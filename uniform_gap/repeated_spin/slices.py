"""Section 7 of "The Sharp Gap with a Repeated Outer Spin": J = 3/2.
Supplement to Appendix E of "The Volume Gap at Five-Valent Vertices". Ordinary labels n, c. Standard Python only."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

threshold = Q(57, 100)**2   # (4.56/8)^2

def size(n, e):
    return n - (3-e)//2

def lam(c, n, e):
    num = (32*c**4-16*e*c**3*n+104*c**3-44*e*c**2*n+101*c**2
           -4*c*n*n-36*e*c*n+25*c-9*n*n-9*e*n)
    return num, 16*(2*c+1)*(2*c+3)

def tiny(n, e):
    h, eta = Q(1, 2), Q(1, 5)
    n2 = n+e*h
    P = lambda x: (n*n-x*x)*x*x
    V = lambda x: (n2*n2-x*x)*(x*x-h*h)
    for d in (0, 1):
        if d == 0:
            p = lambda t: Q(3,16)*P(t+1)*(2*t+5)/(2*t+3)
            q = lambda t: Q(3,16)*V(t+3*h)*t/(t+1)
            scale = 1-Q(4,3)*eta
        else:
            p = lambda t: Q(3,16)*P(t+1)*(2*t-1)/(2*t+1)
            q = lambda t: Q(3,16)*V(t-h)*(t+1)/t
            scale = eta/(1+eta)
        prev = None
        for c in range(1+d, (n if d else size(n,e)+1)):
            pivot = scale*(p(c-1)+q(c))-threshold
            if not d:
                cross = V(c+h)*(2*c+3)*(2*c-1)/(16*c*(c+1))
                cross += Q(P(c+1)*c*(c+2),(2*c+1)*(2*c+3))
                assert cross-Q(4,3)*(p(c-1)+q(c)) == Q(*lam(c,n,e))
                pivot -= eta*Q(*lam(c,n,e))
            if prev is not None:
                pivot -= scale**2*p(c-1)*q(c-1)/prev
            assert pivot > 0
            prev = pivot

def up(x, y):
    assert x>=0 and y>0
    return (x+y-1)//y

L = 1 << 64
def medium(n, e):
    r = f = w = t = 0
    for c in range(1, size(n,e)+1):
        # r <- (1 + q^2 r)/p^2, from row c-1 to column c.
        q64 = 3*((2*n+e)**2-(2*c+1)**2)*(c*c-1)
        r = up((64*L+q64*r)*(2*c+1),12*(n*n-c*c)*c*c*(2*c+3))
        f += r
        a,b = lam(c,n,e)
        w += up(max(0,a)*r,b)
    for c in range(2,n):
        t += up(16*L*(2*c-1),3*(n+c)*c*c*(2*c-3))
        t += up(64*L,3*((2*n+e)**2-(2*c-1)**2)*(c+1))
    limit = 3*L*L*threshold.denominator
    used = (3*f*L+(7*L+3*w)*t)*threshold.numerator
    assert used < limit
    return Q(used,limit)

def tails():
    # Rational majorants for the three entries F0, F1, W (or W/a).
    n, u = 4000, Q(93,10)
    r1 = Q(422,100*n)+Q(16,3*n)*(Q(7,3)*Q(165,100)
            +6*(Q(267,100)*u*u+Q(126,10)*u+Q(93,10)))
    r2 = Q(16,n)+(Q(16,3*n)+Q(32,3*n*(n+2))*u)*(Q(7,3)+16*u*u+Q(2,3)*u)
    n, u = 2000, Q(87,10)
    both = Q(64,3*n*n)*u*u+(Q(7,3)+6*u*u)*(Q(16*65,100*n)+Q(32,3*n*(n+1))*u)
    for name,c in zip(("R1","R2+","T"),(r1,r2,both)):
        assert threshold*c < 1
        print(name, "tail used below", str(up(1000*(threshold*c).numerator,(threshold*c).denominator))+"/1000")

if __name__ == "__main__":
    tails()
    for e in (-1,1):
        for n in range(3,10):
            tiny(n,e)
        cost,n = max((medium(n,e),n) for n in range(10,2000))
        print("e",e,"7 rational pivot checks, 1990 directed integer checks",
              "worst n",n,"below",str(up(10000*cost.numerator,cost.denominator))+"/10000")
