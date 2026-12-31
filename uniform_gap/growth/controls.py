"""Exact finite controls for the supplement. Only the standard tests
of the formulas are at issue here, never an extrapolation to large spins.
All spin inputs to grid() are doubled.
"""
from collections import Counter
from flint import fmpq as Q, fmpq_mat

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def links(j,k):
    m,a=abs(j-k),j+k+2
    return {l:Q((a*a-l*l)*(l*l-m*m),16*(l*l-1))
            for l in range(m+2,a,2)}


def grid(J,o,kernel):
    a,b,c,d=o
    m,n=abs(b-a),abs(d-c)
    assert m%2==0 and (J-n)%2==0 and J-m+2>=n and J+m-2<=c+d
    x,y=links(a,b),links(c,d)
    full=[(l,t) for l in range(m,a+b+1,2) for t in range(n,c+d+1,2)
          if abs(l-t)<=J<=l+t]
    S=[p for p in full if (sum(p)-J)%4==2]
    P=[p for p in full if (sum(p)-J)%4==0]
    ids={p:i for i,p in enumerate(S)}
    # A diagonal similarity on the full rectangle changes the links
    # to 1 in one direction and the squared links in the other.
    z=fmpq_mat(len(P),len(S))
    for i,(l,t) in enumerate(P):
        for p,q in [((l-2,t),1),((l+2,t),x.get(l+2,0)),
                    ((l,t-2),-1),((l,t+2),-y.get(t+2,0))]:
            if p in ids:
                assert q
                z[i,ids[p]]=q
    assert sum(l==m for l,t in S)==m//2
    assert len(S)-z.rank()==kernel
    later=[i for i,(l,t) in enumerate(S) if l>m]
    assert fmpq_mat([[z[i,j] for j in later] for i in range(len(P))]).rank()==len(later)
    return len(S)


def moments(m,a,K):
    # Check the conjugation and highest polynomial coefficient
    # by finite differences on irregularly spaced nodes.
    cnt=Counter()
    o=(a-1-m,a-1+m)
    x=links(*o)
    ns=list(range(m,a))
    u=[Q(l*(l+1),K*K) for l in ns]
    for l in range(m+1,a):
        ratio=Q((2*l+1)*(l+m)*(a-l),(2*l-1)*(l-m)*(a+l))
        assert x[2*l]*ratio==Q((l+m)*(a-l),2*l-1)**2
        assert x[2*l]/ratio==Q((l-m)*(a+l),2*l+1)**2
        cnt["link pairs"]+=1
    for r in range(min(7,len(u)-1)):
        v=[]
        for i,l in enumerate(ns):
            up=Q((l+1+m)*(a-l-1),2*l+1)
            dn=Q((l-m)*(a+l),2*l+1)
            v.append((up*u[i+1]**r if up else 0)+dn*u[i-1]**r)
        for j in range(1,r+1):
            v=[(v[i+1]-v[i])/(u[i+j]-u[i]) for i in range(len(v)-1)]
        assert all(t==a-1-m-2*r for t in v)
        cnt["polynomial identities"]+=1
    return cnt


if __name__=="__main__":
    count=Counter()
    for m in range(7):
        for a in range(m+4,m+30):
            count.update(moments(m,a,9))
    for t in (14,17,22):
        for h in (0,1,2):
            families=[
                ("repeated, integral",0,[t,t,t-2*h,t+2*h],0),
                ("repeated, half-odd",1,[t,t,t-2*h,t+1],0)]
            if h:
                families+=[
                    ("distinct, integral",0,[t,t+2*h,t-2,t+2*h+2],h),
                    ("distinct, exceptional low",1,[t,t+2*h,t-2,t-5],h),
                    ("distinct, exceptional middle",1,[t,t+2*h,t-2,t+1],h),
                    ("distinct, exceptional high",1,[t,t+2*h,t-2,t+2*h+1],h),
                    ("two residues, integral",0,[t,t+2*h,t-1,t+2*h+1],0)]
            for name,odd,o,m in families:
                for J in (12+odd,16+odd):
                    count["source columns"]+=grid(J,o,m)
                    count["tuples"]+=1
                    count[name]+=1
    for name in sorted(count):
        print(name,count[name])
    print("PASS. Source nullity, uniqueness given the initial row and polynomial action.")
