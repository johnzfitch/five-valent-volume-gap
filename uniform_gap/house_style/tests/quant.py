
"""Every displayed inequality of the 10^-12 paper, with its own constants. Reported: worst (needed/allowed), must be <=1."""
import sys,random,math,time,json
import numpy as np
from uni import C,cloud,_tabg
from mpmath import mpf
def allsites(s,col):
    R=[];S=[]
    lim=int(round(s.h2-1)) if (col=='low' or s.int) else int(round(s.h2))
    st=1 if col=='low' else 2
    Sv=np.arange(st,lim+1,2,dtype=float)
    Rv=np.arange(st,2*s.a+2*s.b+4,2,dtype=float)
    R,S=[q.ravel() for q in np.meshgrid(Rv,Sv)]
    k=s.okrect(R,S);R,S=R[k],S[k];x=(R+S)/2;dz=(s.Pi-x)+s.Pf
    k=(dz>=0) if col=='low' else (dz<=0)
    return R[k],S[k]
def f_u(s,R,step):   # f(u) at outputs u+step : u-J=R-1+step
    a=(R-1+step);return 2*_tabg(a/2)*_tabg((a+2*s.h)/2)
def check(s,full,rng=None):
    out={}
    def rec(k,need,allow):
        if np.size(need):
            v=float(np.max(np.asarray(need,float)/np.asarray(allow,float)))
            if v>out.get(k,-1):out[k]=v
    B,A,h,H,P,Q,K,M,m=s.B,s.A,s.h,s.H,s.P,s.Q,s.K,s.M,s.m
    ur,us=allsites(s,'src') if full else cloud(s,'src',False,rng)
    lr,ls=allsites(s,'low') if full else cloud(s,'low',False,rng)
    shift=1. if (s.eq and s.bent and h*Q<=B/128) else 0.
    ep=1/16;pm=lambda R,S:np.minimum(np.minimum((R+S)/2,h+(R-S)/2),h)
    rec('scales: margin M >= 2B',2*B,M)
    am=s.a*m;rec('scales: 3am/4 <= P^2',.75*am,P*P);rec('scales: A^2 <= 2am',A*A,2*am)
    chi=min(A**(1/3),A/m);rec('chi <= 2B^(1/4)',chi,2*B**.25)
    if len(ur):
        w=s.up(ur,us,ep,shift);rho=s.rho(ur,us)
        rec('upper W+ >= B/256',B/256,np.where(w>0,w,1e-300));rec('upper rho W+ >= BK sqrt/192',B*K*np.sqrt(pm(ur,us))/192,np.where(w>0,rho*w,1e-300))
        # coefficient bound 6K on outputs
        r0=.5 if s.D0<0 else ep;tau=1-(ep*s.sgnD if s.bent else r0);x,ww,dz,dw,_,_,_=s.geo(ur,us)
        for e in(-1,1):
            v=(1-r0)*(-dz-dw+e)+H+s.QmP
            if s.bent:v=v+(r0-ep*s.sgnD)*np.maximum(0,(ur-1)+e-s.s0)
            al=np.maximum(v,0)+shift*B/Q
            for ed in(-1,1):
                be=abs(H-((us-h-.5)+ed)+shift*B/Q);rec('coefficients <= 6K',abs(al-tau*f_u(s,ur,e))+be,6*K)
    gplus=math.sqrt(min(A,h,max(1,s.n+.5,A-h)))/192
    if not len(lr):return out,None
    x,w,dz,dw,X,Y,D=s.geo(lr,ls);rho=s.rho(lr,ls);sg=s.sg
    r,q=(lr,ls) if sg==1 else (ls,lr);de=dz;eta=sg*dw;Ys=sg*Y;U=np.minimum(h,w);V=(Q-w)**2/w*(1+Q*Q/(w*w))
    rec('rho >= (x+h)sqrt/2',.5*(x+h)*np.sqrt(pm(lr,ls)),rho)
    D2=4*_tabg((lr-1)/2)*_tabg((lr-1+2*h)/2)*_tabg((ls-1)/2)*_tabg((s.h2-ls)/2);rec('D^2 >= rho/2',rho/2,D2);rec('D^2 <= rho',D2,rho*(1+1e-6))
    # neighbours, base and shifted
    N0=np.zeros(len(lr));N=np.zeros(len(lr))
    for a,b_ in((1,1),(-1,-1),(1,-1),(-1,1)):
        R,S=lr+a,ls+b_;k=(R>=2-1e-9)&(S>=2-1e-9)&(S<=(s.h2-1 if s.int else s.h2)+1e-9)&s.okrect(R,S)
        if k.any():
            v=np.zeros(len(lr));v[k]=s.up(R[k],S[k],ep,0);N0=np.maximum(N0,-v)
            if shift:v[k]=s.up(R[k],S[k],ep,1.)
            N=np.maximum(N,-v)
    k=(x>=A/2)|((x>=A/8)&(Q<=A+h))
    if k.any():rec('neighbour cost (6.2)',N0[k],5e4*(1+de**2+U*(de+1)+np.minimum(U,de+1)*V)[k])
    corner=False
    if s.inner:
        e=s.e;c=s.c;Rr=A+c;a_=2*c/Rr**2;g=(e/Rr)**2;d_=2*g+2*a_*(2*de+q);Cy=h*d_+sg*a_*r*q
        X2=np.maximum(X-4*de,0);Y2=Y-4*dw;T=e+q+de;b0=np.minimum(x,T)
        E=d_*M+e*(de+eta**2/A)+d_*X2+Cy*(np.maximum(Y2,0)+V)
        am1=1e-6 if (A>=100 and e<=A/20) else 0.
        W0,_,_=s.low(lr,ls,'p',0.);rec('middle quadratic 2W0 >= E/4',E/4,np.where(W0>0,2*W0,1e-300))
        W1,b,neg=s.low(lr,ls,'p',am1);rec('middle (7.8)',.14*E+8e-7*M,np.where(W1>0,2*W1,1e-300))
        Wm=W1
        if h<=A/100:
            Wm,b,neg=s.low(lr,ls,'t',1e-6) if am1 or e<=A/20 else s.low(lr,ls,'t',1e-6)
            L=max(h/A,1/math.sqrt(h));rec('middle infimum (7.3)',1e-9*B*K*L,np.where(Wm>0,rho*Wm,1e-300))
        else:corner=True
        rec('middle W- >= 3e-7 M',3e-7*M,np.where(Wm>0,Wm,1e-300));rec('middle size b <= 5b0',b,5*b0)
        rec('middle ratio (7.1)',b*b*N/(K*K*np.where(Wm>0,Wm,1e-300)),1e10*(1+h/K*chi+min(A,Q)/B))
    else:
        L=s.L;t=r/2;v=q/2;T_=s.T
        Wm,b,neg=s.low(lr,ls,'p',1/2048);X2=np.maximum(X-4*de,0)
        G=h+sg*t;gt=sg*(Q-G)*(Q+G)/G;ft=(P-t)*(P+t)/t;D0=(gt-ft)*(gt+ft);hi=t>L
        ok=np.where(Wm>0,Wm,1e-300)
        if hi.any():rec('outer above stop (8.10)',(M-1+np.maximum(D0,0)+q*(X/3+Ys))[hi],2*ok[hi])
        lo=~hi
        if lo.any():
            om=L-t;qq=t/L;d0=2*om/L
            if sg==1:Rw=(Q-w)**2/w*((Q/w)**2+2*Q/w+3);ex=(d0*h/(h+t)*gt**2+(d0*h+qq*q)*Rw)/64
            else:ex=d0*(sg*(Q-w)*(Q+w)/w)**2/64
            rhs=M/8192+qq**2*np.maximum(D0,0)/4096+(d0+qq*q)*X2/64+ex;rec('outer below stop (8.11)',rhs[lo],ok[lo])
        rec('outer W- >= M/8192+X2/64',M/8192+X2/64,ok);rec('outer rho W- >= 1e-10 BK',1e-10*B*K,rho*ok);rec('outer size b <= 3x',b,3*x)
        rec('outer neighbours (8.18)',N0,768*K*np.minimum(1,h/x)*(X+Ys))
        J0=math.sqrt(h) if h<A/2 else 1+chi
        rec('outer ratio (8.1)',b*b*N/(K*K*ok),1e10*J0)
        k=(x<A/500) if T_>P/100 else np.ones(len(x),bool)
        if sg==1 and k.any():rec('outer thin (8.21)',(h*gt**2/(2e6*(h+t)))[k],ok[k])
        if h>=A/2 and Q>12*(A+h):rec('outer huge Q infimum',1e-10*B*K*(1+chi),rho*ok)
        corner=h>=A/2 and Q<=12*(A+h)
    R0=math.sqrt(B)/32
    if corner:
        ok=np.where(Wm>0,Wm,1e-300)
        rec('corner hypothesis W-',6e-7*B,ok);k=x<=A/2
        if k.any():rec('corner hypothesis x<=A/2',1e-4*B,ok[k])
        k=x<=A/8
        if k.any():rec('corner hypothesis x<=A/8',(A**4/(512*x**3))[k],ok[k])
        if abs(h-A)<=R0/4 and R0>4:Wm,b,neg=s.low(lr,ls,'b',am1 if s.inner else 1/2048,1/32);out['corner used']=1.
    if neg<-1e-9*A:out['SIGN VIOLATION']=99.
    ok=np.where(Wm>0,Wm,1e-300);Bm=(rho*ok).min();Bp=gplus*B*K
    Cn=max((B*B*b*b/(rho*ok)).max()/Bm,(B*B*b*b*N/ok).max()/(Bm*Bp));rec('final: cost C <= 5e22',Cn,5e22)
    return out,(1/gplus,Cn)
