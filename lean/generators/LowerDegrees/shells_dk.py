import sys,time
from math import isqrt
L='R:/five-valent-volume-gap/uniform_gap/chirality/layers/'
rd=lambda n:[int(a) for a in open(L+n+'.txt').read().split()]
y48=rd('lower');t48=rd('upper'); print(len(y48),min(y48),len(t48),min(t48),t48[:3],t48[-3:],sum(t48)/2**48,sum(y48)/2**48)
print([i for i,a in enumerate(t48) if a<=0][:3], len([a for a in t48 if a<0]))
def Dt(N,s):
    c=1;o=[]
    for j in range(N+1):
        o.append(((2*j+1)*c<<s)>>(2*j)); c=c*(4*j+2)//(j+1)
    return o
def upper(s,tau,w):
    H=1280;S=1<<s;X=1<<w
    t=[max(0,round(a/2**(48-tau))) for a in t48]
    D=Dt(H+1,s)
    T=sum(a<<(w*k) for k,a in enumerate(t))
    posl=negl=posh=negh=0;ones=0
    for i in range(H+2):
        den=2*(i+1)*(i+2)*S
        P=0
        for j in range(i+1): P=(P<<w)+D[j]*D[i-j]//den
        ones=(ones<<w)+1; Ph=P+2*ones
        if i<=H:
            m=2*(3*i**3+6*i*i-10*i+4) if i else 0; mm=(2*i+1)*H*H   # mu_i=(2/H^2)*(..)/(2i+1)
            M=(m<<tau)//mm
            sh=w*(H+1-i)
            for hi in (0,1):
                p=Ph if hi else P; 
                R=((p*T)>>(w*i))&((1<<(w*(H-i+1)))-1)
                ps=(p<<tau)<<s; ng=(2*i+3)*p*R+(((M+hi)*p)<<sh)*S*(1 if i else 0)
                if hi: posh+=ps;negh+=ng
                else: posl+=ps;negl+=ng
            if i==0: pass
        else:
            c=(2*H*2*(H+3)); d=(2*H+3)   # p_{H+1}*2H=(H+3)/(H+3/2)*2H
            posl+=(P*S*c<<tau)//1 //1 if False else P*S*((c<<tau)//d); posh+=Ph*S*((c<<tau)//d+1)
    mask=X-1
    g=lambda N,n:(N>>(w*n))&mask
    E=0;V=0;sc=S*S<<tau
    mx=0
    for n in range(H+1):
        a=g(posh,n)-g(negl,n);b=g(negh,n)-g(posl,n); e=max(a,b); assert e>=0; E+=e*e; mx=max(mx,e/sc)
    # V <= sum t_n Wh_n ; Wh = negh - mu part; recompute separately
    print(s,tau,w,'E^.5',(E**.5)/sc,mx)
for s,tau,w in((60,44,220),(44,36,180),(40,32,176),(36,30,160)):
    t0=time.time();upper(s,tau,w);print(time.time()-t0)
