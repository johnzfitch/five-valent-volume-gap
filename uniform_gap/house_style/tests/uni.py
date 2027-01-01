
"""Independent test of the two local inequalities (4.3) of the paper, both parities and real data.
Sites are (R,S)=(u-J+1,d+J+1); lower inputs R,S odd (or 1 / >=3 real), sources even (>=2 real)."""
import numpy as np, math
from mpmath import mp, mpf, sqrt as msq, floor as mfl, nint
mp.dps=50
_tb=np.array([math.exp(math.lgamma(k/2+1)-math.lgamma(k/2+.5)) for k in range(0,121)])
def _tabg(t):
    t=np.asarray(t,float);i=np.minimum(np.rint(2*t),120).astype(int);q=t+.25
    return np.where(t<60,_tb[i],np.sqrt(q+1/(32*np.maximum(q,1))))
def sp(x):
    i=int(mfl(x));return i,float(x-i)
class C:
    def __init__(s,B,m,p1,p0,J,integral,s0off=0.,Loff=0.):
        B,m,p1,p0,J=map(mpf,(B,m,p1,p0,J));q=mpf(1)/4
        s.par=(B,m,p1,p0,J);s.int=integral
        a=B+m;b=p1+p0+1;n=abs(p1-p0);h=J+mpf(1)/2;H=J+1
        P=msq(mpf(1)/2+msq(q+(a*a-q)*(m*m-q)));Q=msq(mpf(1)/2+msq(q+(b*b-q)*(n*n-q)))
        De=a*a+m*m-b*b-n*n;s.M=float(De-2*P*P+2*Q*Q);s.De=float(De)
        s.B,s.a,s.b,s.m,s.n,s.h,s.H,s.P,s.Q=map(float,(B,a,b,m,n,h,H,P,Q));s.A=s.P+.5;s.K=s.H+s.P+s.Q
        s.eq=(a==b);c=abs(Q-h);A=P+mpf(1)/2;s.c=float(c);s.sg=1 if Q>=h else -1;s.e=float(A-c);s.inner=c<=A
        s.Pi,s.Pf=sp(P+mpf(1)/2);s.ci,s.cf=sp(Q-h);s.QmP=float(Q-P);s.D0=float(H+Q-P);s.bent=Q>P+2*H
        s.h2=2*s.h
        if s.bent:
            T2=2*(P+Q)
            if s0off is None:     # true grid rounding
                j=mfl((T2-H)/2);c0=[H+2*j,H+2*j+2];s0=c0[0] if abs(c0[0]-T2)<=abs(c0[1]-T2) else c0[1]
            else:s0=T2+s0off
            s.s0=float(s0-H)      # relative: S'=u+1=R+J ; store s0-J-1 => S'-s0=(R-1)-(s0-H)
        if not s.inner:
            sg=s.sg;U=sg*(Q*Q-P*P-h*h)/h;TT=2*P*P/(U+msq(U*U-4*P*P));y=TT if TT>P/100 else TT*mpf('1.01')
            s.T=float(TT);s.L=float(max(0,mp.ceil(y-mpf(1)/2) if Loff is None else y+Loff))
        s.sgnD=1 if De>0 else -1 if De<0 else 0
    def geo(s,R,S):
        x=(R+S)/2;w=s.h+(R-S)/2
        dz=(s.Pi-x)+s.Pf;dw=(s.ci-(R-S)/2)+s.cf      # P-z , Q-w
        z=x-.5;p2=dz*(s.P+z);q2=dw*(s.Q+w)
        with np.errstate(all='ignore'):
            X=p2*(s.P**2+z*z-1)/(z*(z*z-1));Y=q2*(s.Q**2+w*w-1)/(w*(w*w-1))
            D=s.M-(p2*p2+p2)/(z*z-1);Dw=(q2*q2+q2)/(w*w-1)
        one=abs(w-1)<1e-9
        if one.any():
            y1=(s.b**2-2.25)*(2.25-s.n**2)/4;Y=np.where(one,y1,Y);Dw=np.where(one,2*(1-s.Q**2)+y1,Dw)
        return x,w,dz,dw,X,Y,D+Dw
    def rho(s,R,S):return np.sqrt(np.maximum(0,R*(R+s.h2)*S*(s.h2-S+1)))
    def up(s,R,S,ep,sh=0.):
        x,w,dz,dw,X,Y,D=s.geo(R,S);r0=.5 if s.D0<0 else ep;beta=s.h2/2+.5-(S-s.h2/2-.5)   # H-d, d=S-J-1
        beta=s.H-(S-s.h-.5)
        def line(e):
            v=(1-r0)*(-dz-dw+e)+s.H+s.QmP
            if s.bent:v=v+(r0-ep*s.sgnD)*np.maximum(0,(R-1)+e-s.s0)
            return np.maximum(v,0)
        lp,lm=line(1),line(-1);th=(lp-lm)/2;av=(lp+lm)/2
        return .5*((1-th)*D-(av+beta)*X+(av-beta)*Y)-sh*(s.B/s.Q)*X
    def low(s,R,S,opt,am,c0=.05):
        x,w,dz,dw,X,Y,D=s.geo(R,S);A=s.A
        r,q=(R,S) if s.sg==1 else (S,R);eta=s.sg*dw
        if s.inner:
            a_=2*s.c/(A+s.c)**2;g_=(s.e/(A+s.c))**2
            def F(t,e):
                v=t*(g_+a_*(2*dz+q-e))
                if s.e<=A/20:v=v+am*np.clip((t/A-1.51)/.28,0,1)*(-(dz+eta)+e)
                return v
        else:
            L=s.L
            def F(t,e):
                if L<=0:return np.zeros_like(t)
                return np.where(t<2*L,t*(1-t/(2*L))*(1-am*t/(2*L)),0.)
        Fp,Fm=F(r+1,1),F(r-1,-1);Gp,Gm=q+1,q-1
        ap,amm,bp,bm=(Fp,Fm,Gp,Gm) if s.sg==1 else (Gp,Gm,Fp,Fm)
        if opt=='t':
            f=lambda t:am*(t/s.h)*np.clip(2*(1-t/A),0,1);ap=ap+f(R+1);amm=amm+f(R-1)
        if opt=='b':
            R0=c0*math.sqrt(s.B);bb=s.h2-S;f=lambda v:math.sqrt(R0)*np.maximum(0,math.sqrt(R0)-np.sqrt(np.maximum(0,v)));bp=bp+f(bb-1);bm=bm+f(bb+1)
        Wm=.5*(((ap-amm)/2+(bp-bm)/2)*D+((ap+amm)/2+(bp+bm)/2)*X+((bp+bm)/2-(ap+amm)/2)*Y)
        neg=min(ap.min(),amm.min(),bp.min(),bm.min())
        return Wm,np.maximum(abs(ap),abs(amm))+np.maximum(abs(bp),abs(bm)),neg
    def okrect(s,R,S):
        x=(R+S)/2;w=s.h+(R-S)/2;e=1e-9
        return (x>=s.m+1-e)&(x<=s.a+e)&(w>=s.n+.5-e)&(w<=s.b-.5+e)&((w>=2-e)|((abs(w-1)<1e-9)&(abs(s.n-.5)<1e-9)))
def geom(c,lo,hi,step,win):
    S=set(range(-win,win+1));j=win+1.
    while j<2*(hi-lo)+2:S.add(int(j));S.add(-int(j));j*=step
    return [c+t for t in S]
def cloud(s,kind,real,rng,step=1.7,win=3):
    """kind 'low' or 'src'. returns R,S arrays"""
    A,c,h=s.A,s.c,s.h;par=1 if kind=='low' else 0
    crit=[1,2*A,A+c,1.5*A,1.8*A,A,h,2*h,2*A-2*h,h**.5,A**(2/3),A**.5,2*s.m,abs(s.Q-s.h)+A]
    if not s.inner:crit+=[2*s.L,2*s.T,s.L]
    if kind=='src':crit+=[2*s.a,2*(s.P+s.Q)-s.h,s.a]+([s.s0] if s.bent else [])
    hiR=2*s.a+2*s.h
    base=set()
    for q in crit:
        for v in geom(q,1,min(hiR,4*(A+h+s.Q)) if kind=='low' else hiR,step,win):
            if 1<=v<=hiR:base.add(v)
    base=np.array(sorted(base),float)
    if len(base)>140:base=np.array(sorted(rng.sample(list(base),140)))
    lines=[]
    R=base
    if s.sg==-1 or True:
        pairs=[]
        for sc in (1,2*h-1,2*h,h,3,c,A/2):          # fixed S
            for o in (0,2,-2,6,20):pairs.append((R,np.full(len(R),sc+o)))
        for xx in (A,s.m+1,A-3,A-20,.9*A,.75*A,.5*A,A**(2/3),A**.5,A+1,A+2,A+4,1.2*A,s.a,(A+s.a)/2):
            for o in (0,-1,1):pairs.append((R,2*(xx+o)-R))
        for ww in (s.n+.5,2,s.Q,s.Q-3,s.Q+3,s.n+2.5,s.b-.5,s.Q/2,2*s.Q):
            pairs.append((R,R+2*(h-ww)))
        q=base[rng.sample(range(len(base)),min(len(base),40))]
        g=np.meshgrid(q,q);pairs.append((g[0].ravel(),g[1].ravel()))
    R=np.concatenate([p[0] for p in pairs]);S=np.concatenate([p[1] for p in pairs])
    if real:
        if kind=='low':
            f=lambda v:np.where(v<2,1.,np.maximum(v,3.))
        else:f=lambda v:np.maximum(v,2.)
        jit=rng.random()<.5
        if jit:R=R+np.random.default_rng(rng.randrange(1<<30)).uniform(-1,1,len(R))
        R=f(R);S=f(S)
    else:
        f=(lambda v:2*np.floor(v/2)+1) if par else (lambda v:2*np.round(v/2))
        R=f(R);S=f(S)
    k=(R>=(1 if par else 2))&(S>=(1 if par else 2))&(S<=s.h2+(-1 if par else (-1 if s.int else 0))+1*(0 if par else 1)*1)
    # J-d = 2h-S >=1 (lower); source: d<=J => 2h-S>=0 ... (integral: >=1)
    lim=s.h2-1 if par else (s.h2-1 if s.int else s.h2)
    k=(R>=(1 if par else 2))&(S>=(1 if par else 2))&(S<=lim+1e-9)&s.okrect(R,S)
    x=(R+S)/2;dz=(s.Pi-x)+s.Pf
    k&=(dz>=0) if par else (dz<=0)
    if par and not s.inner:
        r=R if s.sg==1 else S;k&=abs(r/2-s.L)>=.5-1e-9
    if not par and s.bent:k&=abs((R-1)-s.s0)>=1-1e-9
    if real:pass
    R,S=R[k],S[k]
    return R,S
def test(s,real,rng,shifts=(0,.3,1.),opts=None,EPS=(1e-4,1e-2,.1,.3),AM=(0.,1e-3,3e-2,.25)):
    ur,us=cloud(s,'src',real,rng);lr,ls=cloud(s,'low',real,rng);BK=s.B*s.K
    sh=shifts if (s.eq and s.bent) else (0,)
    ups=[];ru=s.rho(ur,us) if len(ur) else None
    for ep in EPS:
        for q in sh:
            bp=(s.up(ur,us,ep,q)*ru).min() if len(ur) else 10*BK
            if bp>0:ups.append((BK/bp,ep,q,bp))
    if not ups:return dict(up=math.inf,G1=0,G2=0,opt='-')
    ups.sort()
    if not len(lr):return dict(up=ups[0][0],G1=0,G2=0,opt='-',eps=ups[0][1],sh=ups[0][2])
    rl=s.rho(lr,ls);lows=[]
    for o in (opts or (('p','t','b') if s.h>.02*s.A else ('p','t'))):
        if o=='b' and .05*math.sqrt(s.B)>=s.h:continue
        for am in AM:
            if o=='t' and am==0:continue
            W,b,neg=s.low(lr,ls,o,am)
            if W.min()>0 and neg>=-1e-6*s.A:lows.append((o+str(am),W,b,(W*rl).min()))
    if not lows:return dict(up=ups[0][0],G1=math.inf,G2=math.inf,opt='none')
    best=None
    for u,ep,q,bp in ups[:6]:
        N=np.zeros(len(lr))
        for a,b_ in((1,1),(-1,-1),(1,-1),(-1,1)):
            R,S=lr+a,ls+b_
            k=(R>=2-1e-9)&(S>=2-1e-9)&(S<=(s.h2-1 if s.int else s.h2)+1e-9)&s.okrect(R,S)
            if s.bent:k&=abs((R-1)-s.s0)>=1-1e-9
            if k.any():
                v=np.zeros(len(lr));v[k]=s.up(R[k],S[k],ep,q);N=np.maximum(N,-v)
        for o,W,b,bm in lows:
            g1=(s.B**2*b*b/rl/W).max()/bm;g2=(s.B**2*b*b*N/W).max()/(bm*bp)
            sc=max(u,g1,g2)
            if best is None or sc<best[0]:best=(sc,dict(up=float(u),G1=float(g1),G2=float(g2),opt=o,eps=ep,sh=q))
    return best[1]
