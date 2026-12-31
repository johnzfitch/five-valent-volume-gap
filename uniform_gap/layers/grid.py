"""Exact small-grid checks of Sections 6 and 7. Spin inputs are doubled.

Use monic product vectors as the physical grid basis. Their metric is
diagonal. The full sum acts by multiplication by x+y on the node side.
On the diagonal kernel y=-x, restriction is a rational matrix.
"""
from pathlib import Path
import sys
from flint import fmpq_mat as Mat, fmpq as Q

sys.path.insert(0, str(Path(__file__).resolve().parent))
from profiles import monic, transfer

if not __debug__:
    raise RuntimeError("Assertions required")


def pair(a,d,top=False):
    w = [Q(1)]
    for y in range(-a,a,2):
        t = Q(d+y+2,d-y)
        w.append(w[-1]*Q(a-y,a+y+2)*(1/t if top else t))
    assert w == w[::-1]
    P,h,u = monic(w,a)
    T,n = Q(a+d+2,2), Q(d-a,2)
    for j in range(1,a+1):
        k = T-j if top else n+j
        assert u[j] == (T*T-k*k)*(k*k-n*n)/(4*k*k-1)
    if not top:
        for v in range(a+1):
            assert w[v]*sum(P[j][v]**2/(h[j]*(n+j)*(n+j+1))
                            for j in range(a+1)) == 1/(n*T)
    return w,P,h,u


def traces(a,b,c,d,top):
    m = (c-b)//2
    w = [Q(1)]*(b+1)
    for s in range(b+2,c+1,2):
        w = [v*(s*s-x*x) for x,v in zip(range(-b,b+1,2),w)]
    P,_,_ = monic(w,a)
    z,Y,_,u = pair(a,d,top)
    idx = (b-a)//2
    F,_,_ = monic([w[idx+v]*z[v] for v in range(a+1)],a)
    stages = []
    for k in range(m,0,-1):
        s=b+2*k
        y=[Q(1)]
        for j in range(1,a+1):
            y.append(1-u[j]/(s*s*y[-1]))
        y.append(Q(1))
        assert all(t>0 for t in y)
        x=[1-Q(i*(b+1-i),s*(2*i+2*k-1)) for i in range(a+2)]
        stages.append((x,y))
        u=[Q(0)]+[u[j]*y[j+1]/y[j-1] for j in range(1,a+1)]
        z=[v*(s*s-j*j) for j,v in zip(range(-a,a+1,2),z)]
        assert monic(z,a)[2] == u
    for r in range(a+1):
        coeff=transfer(r,stages[::-1])
        for v in range(a+1):
            assert sum(coeff[i]*P[i][idx+v]*Y[r-i][v]
                       for i in range(r+1)) == F[r][v]
    return (a+1)**2


def diag(v):
    G=Mat(len(v),len(v))
    for i,t in enumerate(v):
        G[i,i]=t
    return G


def select_columns(M,js):
    return Mat([[M[i,j] for j in js] for i in range(M.nrows())])


def grid(a,b,c,d,counts):
    w,P,h,u=pair(b,c)
    z,Y,g,t=pair(a,d)
    sites=[(i,j) for i in range(b+1) for j in range(a+1)]
    labels=[(c-b+2*i,d-a+2*j) for i,j in sites]
    idx=(b-a)//2
    M=Mat([[P[i][idx+v]*Y[j][a-v] for i,j in sites] for v in range(a+1)])
    W=diag([w[idx+v]*z[a-v] for v in range(a+1)])
    adj=diag([1/(h[i]*g[j]) for i,j in sites])*M.transpose()*W
    assert M*adj == diag([1]*(a+1))
    Z=Mat(len(sites),len(sites))
    for l,(i,j) in enumerate(sites):
        if i<b: Z[l+a+1,l]=1
        if i>0: Z[l-a-1,l]=u[i]
        if j<a: Z[l+1,l]=1
        if j>0: Z[l-1,l]=t[j]
    assert not any((M*Z).entries()) and not any((Z*adj).entries())
    assert Z.rank() == len(sites)-(a+1)
    for J in range(1,a+b+c+d+1):
        if (J+a+b+c+d)%2:
            continue
        def inside(i):
            x,y=labels[i]
            return abs(x-y)<=J<=x+y
        def odd(i):
            x,y=labels[i]
            return (x+y-J)%4==2
        S=[i for i in range(len(sites)) if inside(i) and odd(i)]
        if not S:
            continue
        A=select_columns(Z,S)
        leaks=any(A[k,j] for k in range(len(sites)) if not inside(k)
                  for j in range(len(S)))
        if J%2 and J+d<a+b+c:
            counts['excluded leaking grids']+=int(leaks)
            continue
        assert not leaks
        counts['integral']+=int(J%2==0)
        counts['half odd']+=int(J%2==1)
        counts['D equals C']+=int(d==c)
        counts['boundary half odd']+=int(J%2 and J+d==a+b+c)
        ext=[i for i in range(a+1) if not inside(i) and odd(i)]
        R=select_columns(M,S)
        if ext:
            U=select_columns(M,ext)
            dual=U.transpose()*W
            R=R-U*(dual*U).solve(dual*R)
        # The correction is the projection to the part of the diagonal
        # kernel orthogonal to the exterior first-row images.
        corr=adj*R
        assert all(not corr[i,j] for i in range(len(sites)) if i not in S
                   for j in range(len(S)))
        assert not any((Z*corr).entries())
        assert corr.rank()==len(S)-A.rank()==sum(i<=a for i in S)
        counts['source columns']+=len(S)


if __name__ == "__main__":
    from collections import Counter
    counts=Counter()
    for a in range(1,6):
        for b in [a+2,a+4]:
            for c in [b+2,b+4]:
                for d in [c,c+1,c+2,c+5,c+12]:
                    grid(a,b,c,d,counts)
                    counts['tuples']+=1
                    for top in [False,True]:
                        counts['trace equalities']+=traces(a,b,c,d,top)
    for a,b,c,d in [(10,12,18,19),(15,19,27,27),(12,14,16,10001)]:
        for top in [False,True]:
            counts['trace equalities']+=traces(a,b,c,d,top)
    for key in sorted(counts):
        print(key,counts[key])
    assert counts['excluded leaking grids']>0 and counts['boundary half odd']>0
    print("PASS. Exact weighted projections, ranks, support and both endpoint transfers.")
