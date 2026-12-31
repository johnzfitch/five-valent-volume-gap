"""Exploratory fits of the lowest half-step level. No proof uses a fit."""
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parent))
from finite import estimate


def refine(k):
    # a is integral. Sample near the putative minimum at fixed K.
    a0=k*k//2
    step=max(1,round(a0/300))
    rows=[]
    for i in range(-5,4):
        a=a0+step*i
        size,raw,y,defect=estimate(k,a)
        x=k*k/a
        print(f"{k:3d} {a:5d} {x:.7f} {raw:.9f} {y:.9f} {defect:.1e}",flush=True)
        rows.append((x,y))
    x,y=np.array(rows).T
    p=np.polynomial.Polynomial.fit(x-2,y,4)
    roots=p.deriv().roots()
    u,=[z.real for z in roots if z.imag==0 and x.min()-2<z.real<x.max()-2]
    assert p.deriv(2)(u)>0
    print("K",k,"fit K^2/a",round(u+2,7),"centered",round(p(u),9),
          "derivative at 2",round(p.deriv()(0),7),
          "largest sample error","%.2g"%max(abs(p(x-2)-y)))
    return u+2,p(u),y[5]


if __name__=="__main__":
    print("K   a     K^2/a     q/(J sqrt(j))   centered    defect")
    ks=[24,32,40,48,64]
    rows=np.array([refine(k) for k in ks])
    print("Linear extrapolations in 1/K^2, using only the last two K at each step")
    print("  K     K^2/a          min         value at 2")
    for i in range(1,len(ks)):
        x,y=ks[i-1]**2,ks[i]**2
        v=(rows[i]*y-rows[i-1]*x)/(y-x)
        print(f"{ks[i]:3d}",*(f"{t:.9f}" for t in v))
