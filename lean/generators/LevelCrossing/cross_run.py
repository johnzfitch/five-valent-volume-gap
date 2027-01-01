# The whole program of LevelCrossing (uv, wl, chain, quotients) with Python integers: G1 = (R1-R0)/a and G2 = (Rinf-R0)/a as balls.
import sys
from cross_int import *
from fractions import Fraction as Fr
def sz(b): return nrm(b)+b.er
def wd(b,e): return B(b.re,b.im,b.er+e)
def sg(s,a): return a if s else neg(a)
def sub(a,b): return add(a,neg(b))
def uvl(W,s,a,D,H,f):
    u1,u2,u3=nat(W,1),zero,zero; v1,v2,v3=zero,sg(s,neg(nat(W,2))),zero; S,S1,R,R1=nat(W,1),zero,zero,zero
    for n in range(f):
        m=2*n;n1=n+1;d=n1*(n1+1)
        c1=sg(s,add(nml(4,a),neg(nat(W,2*(n1*(m+1))))));c2=nml(2,D);c3=sg(s,H)
        u0=rd(mac(mac(mac(zero,c1,u1),c2,u2),c3,u3),8*W*d)
        r=add(nml(8*(m+3),u0),nml(4*m+6,sg(s,u1)))
        v0=rd(mac(mac(mac(mac(zero,c1,v1),c2,v2),c3,v3),a,r),8*W*d)
        S=add(S,u0);S1=add(S1,nml(n1,u0));R=add(R,v0);R1=add(R1,nml(n1,v0))
        u1,u2,u3,v1,v2,v3=u0,u1,u2,v0,v1,v2
    m=sz(u1)+sz(u2)+sz(u3)+sz(v1)+sz(v2)+sz(v3); k=(3*f+12)*m
    return wd(S,3*m),wd(S1,k),wd(R,3*m),wd(R1,k)
def wll(W,e,A,D,H,f):
    x1,x2,x3,S,S1=nat(W,1),zero,zero,nat(W,1),zero
    for n in range(f):
        n1=n+1;d=n1*(2*n+2*e+1)
        x0=rd(mac(mac(mac(zero,add(nat(W,4*d),neg(nml(8,A))),x1),neg(nml(4,D)),x2),neg(nml(2,H)),x3),8*W*d)
        S=add(S,x0);S1=add(S1,nml(n1,x0));x1,x2,x3=x0,x1,x2
    m=sz(x1)+sz(x2)+sz(x3)
    return wd(S,3*m),wd(S1,(3*f+12)*m)
def dv(W,x,y):
    d=y.re**2+y.im**2
    q=B(idv((x.re*y.re+x.im*y.im)*W,d),idv((x.im*y.re-x.re*y.im)*W,d),0)
    r=mac(nml(W,x),neg(q),y); l=nrm(y)-2*y.er
    assert l>0,"dv"
    return B(q.re,q.im,2*sz(r)//l+1)
def mul(W,x,y): return rd(mac(zero,x,y),W)
def step(W,M,P,Q,a,D,H,ys):
    d=P+Q
    T=rd(nat(W,P),d)
    Q0=rd(nml(P,add(add(nat(W,Q*Q),neg(nml(2*Q*Q,a))),neg(add(nml(2*P*Q,D),nml(2*P*P,H))))),d*Q*Q)
    Q1=neg(rd(nml(P*P,add(nml(Q,D),nml(2*P,H))),2*d*Q*Q)); Q2=neg(rd(nml(P*P*P,H),8*d*Q*Q))
    assert 9*sz(Q0)+12*sz(Q1)+16*sz(Q2)<=36*W*(M+1)*(M+2),"M"
    o=[]
    for y0,y1 in ys:
        x1=rd(y1,4)
        x1,x2,x3,x4,S,S1=tay(W,T,Q0,Q1,Q2,M,0,x1,y0,zero,zero,add(y0,x1),x1)
        m=sz(x1)+sz(x2)+sz(x3)+sz(x4)
        o.append((wd(S,3*m),nml(5,wd(S1,(3*(M+1)+12)*m))))
    return o
def inp(W,E,r): # E, rho balls -> a,D,H
    r2=mul(W,r,r)
    return add(E,rd(add(nml(6,r),sub(r2,nat(W,1))),16)),rd(add(nml(3,r),r2),4),rd(r2,4)
def ev(W,M0,N,M,E,r,verbose=False):
    a,D,H=inp(W,E,r)
    assert max(sz(a),sz(D),sz(H))<=W
    S,S1,R,R1=uvl(W,True,a,D,H,M0); s,s1,t,t1=uvl(W,False,a,D,H,M0)
    e,e1=wll(W,0,add(sub(a,D),H),sub(D,nml(2,H)),H,M0); o,o1=wll(W,1,add(sub(a,D),H),sub(D,nml(2,H)),H,M0)
    e1=nml(2,e1);o1=add(o,nml(2,o1))
    u0,u1=s,neg(nml(2,s1)); x0=add(nat(W,2),t);x1=add(sub(nat(W,4),nml(2,t1)),nml(2,mul(W,a,s)))
    X=lambda a,b,c,d: rd(mac(mac(zero,a,b),neg(c),d),W)
    dl=X(e,o1,e1,o); A=X(u0,o1,o,u1);Bt=X(e,u1,e1,u0);C=X(x0,o1,o,x1);F=X(e,x1,e1,x0)
    for b in (dl,A,Bt,a): assert nrm(b)-2*b.er>0
    R0=dv(W,C,A);R1_=dv(W,F,Bt)
    G1=dv(W,sub(R1_,R0),a)
    U=(S,S1);V=(sub(R,nat(W,2)),sub(add(nat(W,2),R1),mul(W,a,S)))
    w0=X(U[0],V[1],V[0],U[1]); q=dv(W,U[1],U[0])
    assert q.re-q.er>=-(66*W//100),"up"
    ys=[U,V];P,Q=1,2
    for n in range(N): ys=step(W,M,P,Q,a,D,H,ys);P*=5;Q*=4
    u,v=ys[0][0],ys[1][0]
    l=nrm(u)-2*u.er; assert l>0
    err=24*sz(w0)*W*W//(l*l)+1
    Ri=wd(dv(W,v,u),err)
    G2=dv(W,sub(Ri,R0),a)
    if verbose:
        for nm,b in dict(a=a,U0=U[0],U1=U[1],w0=w0,dl=dl,A=A,B=Bt,R0=R0,R1=R1_,u=u,v=v,Ri=Ri,G1=G1,G2=G2,q=q).items(): print(nm,b.val(W),b.er/W)
    return G1,G2
cs=["0.03658657798795150505240335034825620976195930955113046024","0.5596236493192757264203031768260406735967871653611030161","0.3219267833970523277825837230784463963753684352484194036","1.173968707201284195600074084951101679929873838343950850"]
t1,t2,sig,p=map(Fr,cs)
def ball(W,re,im,rad=0): return B(int(re*W),int(im*W),int(rad*W)+2)
if __name__=="__main__":
    for i in (0,1):
        print("branch",i+1)
        W=2**60; rE=Fr(1,200) ;rp=Fr(1,20)
        E=ball(W,[t1,t2][i],sig/4,rE);r=ball(W,p/10**5,0,rp/10**5)
        ev(W,24,0,34,E,r,True)
        W=2**150
        for N,M in ((40,50),(60,60),(73,70)):
            try:
                g=ev(W,60,N,M,ball(W,[t1,t2][i],sig/4),ball(W,p/10**5,0))
                print(N,M,[(b.val(W),b.er/W) for b in g])
            except AssertionError as x: print(N,M,x)
