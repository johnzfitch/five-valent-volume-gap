
import sys,random,math,time,json
from uni import *
def mk(kind,v,rng):
    """v=(p,m,g,y,J) floats/ints. returns C or None"""
    p,m,g,y,J=v
    if kind=='int':            # p0=p+m+y, all one class, J integer, y>=1
        p1=p-g;p0=p+m+y
        if p1<.5 or y<1 or g<1 or m<1 or J<1 or p0-p1>=8*(J+1):return None
        return C(2*p+1,m,p1,p0,J,True,None,None)
    if kind=='eq':
        p1=p-g;p0=p+m+g
        if p1<.5 or g<1 or m<1 or J<1 or p0-p1>=8*(J+1):return None
        return C(2*p+1,m,p1,p0,J,True,None,None)
    if kind=='real1':
        p1=p-g;p0=p1+y;n=abs(y)
        if p1<.5 or p0<.5 or g<1 or m<1 or J<.5:return None
        if min(abs(p0-p1),abs(p0-p),abs(p0-p-m))<.5 or not(n==.5 or n>=1.5) or abs(m-n)<.5 or abs(p1+p0-2*p-m)<.5:return None
        if max(p+m,p0)-min(p1,p0)>=8*(J+1):return None
        return C(2*p+1,m,p1,p0,J,False,rng.uniform(-1,1),rng.uniform(-.5,.5))
    if kind=='real2':
        p,m,g,y,J=map(mpf,(p,m,g,y,J));p1=p-g;p0=p+m+(g if y==0 else y)
        if y!=0 and (abs(y-g)<1 or y<1):return None
        if p1<.5 or g<1 or m<1 or J<.5 or p0-p1>=8*(J+1):return None
        return C(2*p+1,m,p1,p0,J,True,rng.uniform(-1,1),rng.uniform(-.5,.5))
def cand(kind,rng,lb):
    real=kind.startswith('real');B=10**lb*rng.uniform(.5,1.5);p=B/2
    m=10**rng.uniform(0,lb+1.2) if rng.random()<.75 else rng.randrange(1,6)
    A=math.sqrt((B+m)*m);u=rng.random()
    if u<.3:h=10**rng.uniform(math.log10(max(1,m/8)),math.log10(8*(A+B)))
    elif u<.5:h=abs(A*(1+rng.gauss(0,1)*10**rng.uniform(-6,0)))+1
    elif u<.8:h=max(m/8,1)*10**rng.uniform(0,1.5)
    else:h=rng.randrange(1,8)+m/8
    J=max(1,h);g=10**rng.uniform(0,math.log10(4*h+2)) if rng.random()<.6 else rng.randrange(1,4)
    y=10**rng.uniform(0,math.log10(4*h+2)) if rng.random()<.6 else rng.randrange(1,5)
    if kind=='real1':
        y=rng.choice([1,1,1,-1])*(m+rng.choice([-.5,.5]) if rng.random()<.4 else .5 if rng.random()<.2 else 10**rng.uniform(.2,math.log10(8*h+2)))
        if rng.random()<.25:y=m+2*g+rng.choice([-.5,.5,-.6,.6])   # |a-b| at its minimum
    if kind=='real2' and rng.random()<.6:y=0
    v=[p,m,g,y,J]
    if not real:v=[math.floor(p)+rng.choice([0,.5]),max(1,round(m)),max(1,round(g)),max(1,round(y)),max(1,round(J))]
    return v
def mutate(kind,rng,v):
    real=kind.startswith('real');v=list(v);k=rng.randrange(5)
    if v[k]==0:k=4
    s=rng.choice([1e-6,1e-4,1e-2,.1,.5]);x=v[k]*math.exp(rng.gauss(0,s))
    if real:
        if rng.random()<.3:x=v[k]+rng.choice([-1,1,-.5,.5])
        v[k]=x
    else:
        off=v[k]-math.floor(v[k]);x=round(x-off)+off;v[k]=x if x!=v[k] else x+rng.choice([-2,-1,1,2])
    return v
def run(kind,lb,seed,secs,shifts,opts=None):
    rng=random.Random(seed*1000+lb*7+len(kind));real=kind.startswith('real');res={k:[-1,None] for k in('up','G1','G2')};n=0;t0=time.time();bent=0
    def go(v):
        s=mk(kind,v,rng)
        if s is None:return 0
        nonlocal bent;bent+=s.bent and s.eq
        r=test(s,real,rng,shifts=shifts,opts=opts)
        for q in res:
            if r[q]>res[q][0]:res[q]=[r[q],[float('%.12g'%float(t)) for t in v],r.get('opt'),r.get('eps'),r.get('sh')]
        return 1
    while time.time()-t0<secs*.4:n+=go(cand(kind,rng,lb))
    for q in res:
        t1=time.time()
        while time.time()-t1<secs*.2 and res[q][1]:
            v=mutate(kind,rng,res[q][1])
            if .2<2*v[0]/10**lb<5:n+=go(v)
    return dict(kind=kind,lb=lb,n=n,bent_eq=bent,res=res)
if __name__=='__main__':
    kind,lb,seed,secs,mode=sys.argv[1:6]
    print(json.dumps(run(kind,int(lb),int(seed),float(secs),(0,) if mode=='noshift' else (0,.3,1.))))
