
import sys,json,random,time
from quant import *
import uhunt
mode=sys.argv[1]
tot={};n=0;worst=(0,None);wh={}
def upd(o,c,t):
    global worst,n
    n+=1
    for k,v in o.items():
        if v>tot.get(k,-1):tot[k]=v;wh[k]=t
    if c and 2/(50*c[0]+8*max(1,c[1])**.5):
        q=2/(50*c[0]+8*max(1,c[1])**.5)
        if worst[1] is None or q<worst[0]:worst=(q,t)
if mode=='exh':
    part,parts,top=map(int,sys.argv[2:5]);i=0
    for p1 in range(1,top-1):                      # doubled spins
        for p in range(p1+2,top+1,2):
            for p3 in range(p+2,top+1,2):
                for p0 in range(1,top+1):
                    same=(p0-p1)%2==0
                    if same and p0<=p3:continue
                    for J in range(2 if same else 1,p1+p+p3+p0+1,2):
                        q=[p1,p,p3,p0]
                        if max(q)-min(q)>=8*(J+2):continue
                        i+=1
                        if i%parts!=part:continue
                        s=C(p+1,(p3-p)//2,p1/2,p0/2,J/2,same,None,None);o,c=check(s,True);upd(o,c,[J/2,p1/2,p/2,p3/2,p0/2])
else:
    kind,lb,seed,secs=sys.argv[2],float(sys.argv[3]),int(sys.argv[4]),float(sys.argv[5]);rng=random.Random(seed*97+int(lb*10)+len(kind))
    def mk(v):
        p,m,g,y,J=v
        if g<1 or m<1:return None
        p1=p-g
        if kind=='half':
            y=int(y)*2+1;p0=p1+(y/2 if rng.random()<.8 else -y/2);J=max(0,int(J))+.5
            if p1<.5 or p0<.5 or max(p+m,p0)-min(p1,p0)>=8*(J+1) :return None
            return C(2*p+1,m,p1,p0,J,False,None,None)
        p0=p+m+(g if kind=='eq' else y)
        if p1<.5 or y<1 or J<1 or p0-p1>=8*(J+1):return None
        return C(2*p+1,m,p1,p0,J,True,None,None)
    t0=time.time();best={}
    while time.time()-t0<secs*.5:
        v=uhunt.cand('int',rng,lb)
        if kind=='half' and rng.random()<.4:v[3]=max(0,v[1]+rng.choice([-1,0]))
        s=mk(v)
        if s is None:continue
        o,c=check(s,False,rng)
        for k,a in o.items():
            if a>best.get(k,(-1,))[0]:best[k]=(a,v)
        upd(o,c,[float(z) for z in v])
    ks=list(best)
    while time.time()-t0<secs:
        k=rng.choice(ks);v=uhunt.mutate('int',rng,best[k][1]);v=[max(0 if (i==3 and kind=='half') else 1,z) for i,z in enumerate(v)]
        if not .2<2*v[0]/10**lb<5:continue
        s=mk(v)
        if s is None:continue
        o,c=check(s,False,rng)
        for k2,a in o.items():
            if a>best.get(k2,(-1,))[0]:best[k2]=(a,v)
        upd(o,c,[float(z) for z in v])
print(json.dumps(dict(n=n,tot=tot,wh=wh,worst=worst)))
