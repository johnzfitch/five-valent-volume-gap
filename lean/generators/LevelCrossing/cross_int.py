# The integer program of LevelCrossing/BallCode.lean, line by line, with the arithmetic of Python integers.
class B:
    __slots__=("re","im","er")
    def __init__(s,re,im,er): s.re,s.im,s.er=re,im,er
    def lean(s): return "⟨%d, %d, %d⟩"%(s.re,s.im,s.er)
    def val(s,W): return complex(s.re/W,s.im/W)
def nrm(b): return abs(b.re)+abs(b.im)
def idv(a,d): return a//d if a>=0 else -((-a)//d)
def mac(a,c,x): return B(a.re+c.re*x.re-c.im*x.im,a.im+c.re*x.im+c.im*x.re,a.er+nrm(c)*x.er+c.er*(nrm(x)+x.er))
def rd(a,d): return B(idv(a.re,d),idv(a.im,d),a.er//d+3)
def add(a,b): return B(a.re+b.re,a.im+b.im,a.er+b.er)
def neg(a): return B(-a.re,-a.im,a.er)
def nml(n,a): return B(n*a.re,n*a.im,n*a.er)
def nat(W,n): return B(n*W,0,0)
zero=B(0,0,0)
def tay(W,T,Q0,Q1,Q2,fuel,n,x1,x2,x3,x4,S,S1):
    for _ in range(fuel):
        m=2*n;n1=n+1
        c1=nml(4*n1,add(nat(W,m+4),nml(m+1,T)));c2=add(nml(n*(m+3),T),Q0)
        s=mac(mac(mac(mac(zero,c1,x1),c2,x2),Q1,x3),Q2,x4)
        x0=neg(rd(s,32*W*n1*(n1+1)))
        S=add(S,x0);S1=add(S1,nml(n1+1,x0));n,x1,x2,x3,x4=n1,x0,x1,x2,x3
    return x1,x2,x3,x4,S,S1
