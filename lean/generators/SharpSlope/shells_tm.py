import numpy as np, shells_later as SL
class T:
    # c + sum a_i eps_i + [-e,e]; exact float ops, optional rounding emulation with precision P
    __slots__=('c','a','e')
    cnt={'mul':0,'add':0,'smul':0,'inv':0,'sqrt':0,'sq':0}
    P=None
    def __init__(s,c,a,e): s.c=c;s.a=a;s.e=e
    def rad(s): return abs(s.a[0])+abs(s.a[1])+abs(s.a[2])+s.e
    @staticmethod
    def rd(c,a,e):
        if T.P is None: return T(c,a,e)
        S=2.0**T.P; r=lambda t:np.floor(t*S)/S
        return T(r(c),[r(x) for x in a],np.ceil(e*S+4)/S)
    def __add__(s,o):
        if not isinstance(o,T): return T(s.c+o,s.a,s.e)
        T.cnt['add']+=1
        return T(s.c+o.c,[x+y for x,y in zip(s.a,o.a)],s.e+o.e)
    __radd__=__add__
    def __neg__(s): return T(-s.c,[-x for x in s.a],s.e)
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        if not isinstance(o,T): T.cnt['smul']+=1; return T.rd(s.c*o,[x*o for x in s.a],s.e*abs(o))
        T.cnt['mul']+=1
        ra=s.rad();rb=o.rad()
        return T.rd(s.c*o.c,[s.c*y+o.c*x for x,y in zip(s.a,o.a)],abs(s.c)*o.e+abs(o.c)*s.e+ra*rb)
    __rmul__=__mul__
    def sq(s): 
        T.cnt['sq']+=1; r=s.rad(); return T.rd(s.c*s.c,[2*s.c*x for x in s.a],2*abs(s.c)*s.e+r*r)
    def inv(s):
        T.cnt['inv']+=1
        r=s.rad();c=s.c;ok=c>r;i=1/c
        return T.rd(i,[-x*i*i for x in s.a],np.where(ok,s.e*i*i+r*r*i*i/np.where(ok,c-r,1),np.inf))
    def __truediv__(s,o): return s*(o.inv() if isinstance(o,T) else 1/o)
    def __rtruediv__(s,o): return s.inv()*o
    def sqrt(s):
        T.cnt['sqrt']+=1
        c=s.c;r=s.rad();ok=c>r;q=np.sqrt(np.maximum(c,1e-30)); m=np.sqrt(np.maximum(c-r,0))
        d=r/(q+m)
        return T.rd(q,[x/(2*q) for x in s.a],np.where(ok|(c>=r),s.e/(2*q)+d*d/(2*q),np.inf))
    @property
    def l(s): return s.c-s.rad()
def run(nl,nh,tests=SL.tests,maxit=40,scale=(2,.5,2),keep=False):
    B=np.array([[nl,nh,0,1,0,2.5]]); acc=exc=bad=0; K=[]
    for it in range(maxit):
        if len(B)==0: break
        lo=B[:,0::2];hi=B[:,1::2];m=(lo+hi)/2;r=(hi-lo)/2;z=np.zeros(len(B))
        vs=[T(m[:,j],[r[:,i] if i==j else z for i in range(3)],z) for j in range(3)]
        with np.errstate(all='ignore'): R=tests(*vs)
        g=lambda k:np.nan_to_num(R[k].l,nan=-1)
        ex=(3*(lo[:,1]**2*lo[:,2]**4)>2)|((2+43*lo[:,0])*lo[:,1]**2*lo[:,2]**4>2)
        ok=(g('N1')>0)&(g('N2')>0)&(g('N3')>0)&(g('N4')>0)&((g('N0')>0)|((g('JJ')>0)&(g('p0')>0)&(g('t1')>0)&(g('t2')>0)))
        acc+=(ok&~ex).sum();exc+=ex.sum()
        if keep: K.append(B[ok&~ex])
        P=B[~ok&~ex]; bad+=len(P)
        if len(P)==0: break
        s=(P[:,1::2]-P[:,0::2])*np.array(scale)
        if nl==nh: s[:,0]=-1
        j=s.argmax(1);k=np.arange(len(P));mm=(P[k,2*j]+P[k,2*j+1])/2
        P1=P.copy();P1[k,2*j+1]=mm;P2=P.copy();P2[k,2*j]=mm
        B=np.concatenate([P1,P2])
        if len(B)>3e6: print('big');break
    return (acc,exc,bad,it),K
if __name__=='__main__':
    v=[T(np.array([.2]),[np.array([.01])]*3,np.array([0.])) for _ in range(3)]
    for k in T.cnt:T.cnt[k]=0
    SL.tests(*v); print(T.cnt)
    for nl,nh in ((.5,.5),(1/63,1/63),(0,1/64),(0,.5)): print(nl,nh,run(nl,nh)[0],flush=True)
    for P in (48,40,32,28): T.P=P; print(P,run(0,.5)[0],flush=True)
