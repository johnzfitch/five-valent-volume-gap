"""Certificate for Theorem 1.3 of "Logarithms at the Physical Boundary". Written by OpenAI Codex.
It needs jets.py in the same folder. Run without -O: python wronskian.py n N, with (n, N) = (3, 555), (4, 990).
"""
from pathlib import Path
import runpy
from flint import arb_poly as P
import itertools
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name("jets.py"))).items() if not k.startswith('_')})
print(n,N,flush=True)
E=euler(frob())
ctx.prec=800
def check_W():
    Y=P([0,1])
    B=Y*(1-Y)
    J=[]
    fac=R(2)/3
    M=[sum(sum(abs(c) for c in row[i])*fac**k for k,row in enumerate(E)) for i in range(n)]
    for i in range(n):
        entries=[P([row[i][j] for row in E]) for j in range(n)]+[P([])]
        r=[]
        for j in range(n):
            r.append(entries[0]*(1/R(factorial(j))))
            entries=[B*entries[k].derivative()+entries[k+1] for k in range(n)]+[P([])]
        J.append(r)
    W=P([])
    for p in itertools.permutations(range(n)):
        a=P([1])
        for i,j in enumerate(p):
            a=a*J[i][j]*(-1)**sum(k>j for k in p[:i])
        W+=a
    h=n*(n-1)
    for k in range(h): assert W[k].contains(0)
    W=W.right_shift(h)
    # Bound error for x^j f^(j)/j! by Cauchy on the relative disk.
    C=1000*(100*(n+1)**2)**n
    d=C*100*(n+1)**2*(N+2)*(R(76)/100)**N
    error=R(factorial(n))*2**h
    for m in M: error*=m
    accum=0
    for bits in range(1,2**n):
        q=1
        for j in range(n):
            q*=500*L*d*(512*L)**j if (bits>>j)&1 else 2*32**j
        accum+=q
    error*=accum
    print('M',[m.str(4) for m in M],'err',error.str(5),'end',W(R(1)/2).str(6),flush=True)
    W-=error
    # Bernstein coefficients multiplied by positive constants
    D=W.degree()
    F=[R(factorial(i)) for i in range(D+1)]
    b=P([W[k]*F[D-k]/2**k for k in range(D+1)])*P([1/r for r in F])
    bad=[i for i in range(D+1) if not b[i]>0]
    print('degree',D,'bad',len(bad),bad[:3],flush=True)
    assert not bad
    print('PASS')
check_W()
