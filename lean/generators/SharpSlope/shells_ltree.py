import re,pickle,sys
from math import isqrt
src=open('R:/five-valent-volume-gap/lean/SharpSlope/LaterCode.lean',encoding='utf8').read()
body=src[src.index('@[reducible] def prog'):src.index('/-! ### Linear forms')]
body=re.sub(r'--.*','',body)
main,fbs=body.split('match fb with'); fbf,fbt=fbs.split('| true =>')
def parse(s):
    out=[]
    for m in re.finditer(r'o\.pos (\S+)|o\.(\w+) ((?:\([^)]*\)|\S+)(?: (?!fun)\S+)?) fun (\S+) =>',s):
        if m[1]: out.append(('pos',m[1],None,None))
        else:
            a=m[3].split(); out.append((m[2],a[0].strip('()'),a[1] if len(a)>1 else None,m[4]))
    return out
P0=parse(main);PF=parse(fbf);PT=parse(fbt)
print(len(P0),len(PF),len(PT))
U=2**40
def rad(s): return abs(s[1])+abs(s[2])+abs(s[3])+s[4]
class Fail(Exception): pass
def step(op,s,t,env,L):
    c,a,b,d,e=s
    if op=='add': return tuple(p+q for p,q in zip(s,t))
    if op=='sub': return tuple(p-q for p,q in zip(s[:4],t[:4]))+(e+t[4],)
    if op=='mul':
        C,A,B,D,E=t
        return (c*C//U,(c*A+C*a)//U,(c*B+C*b)//U,(c*D+C*d)//U,(abs(c)*E+abs(C)*e+rad(s)*rad(t))//U+5)
    if op=='sq':
        r=rad(s); cc=2*c; return (c*c//U,cc*a//U,cc*b//U,cc*d//U,(abs(cc)*e+r*r)//U+5)
    if op=='inv':
        r=rad(s)
        if not c>r: raise Fail
        j=U**3//(c*c)
        return (U*U//c,-(j*a//U),-(j*b//U),-(j*d//U),e*(j+1)//U+r*r*(j+1)//(U*(c-r))+r//U+8)
    if op=='sqrt':
        r=rad(s)
        if not c>r: raise Fail
        N=U*c; q=2**((N.bit_length()-1+1)//2)
        for _ in range(6): q=(q+N//q)//2
        q2=2*q;E=abs(N-q*q);m=min(U*(c-r)//q,q);D=(E+U*r)//(q+m)+1
        return (q,U*a//q2,U*b//q2,U*d//q2,(E+U*e+D*D)//q2+5)
def ex(prog,env):
    for op,a,b,o in prog:
        if op=='pos':
            s=env[a]
            if not s[0]>rad(s): return False
            continue
        if op in('addc','subc','mulc','divc'):
            k=int(a);s=env[b]
            if op=='addc': env[o]=(s[0]+k*U,)+s[1:]
            elif op=='subc': env[o]=(k*U-s[0],-s[1],-s[2],-s[3],s[4])
            elif op=='mulc': env[o]=tuple(k*t for t in s)
            else: env[o]=tuple(t//(k+1) for t in s[:4])+(s[4]//(k+1)+5,)
            continue
        try: env[o]=step(op,env[a],env[b] if b else None,env,None)
        except Fail: return False
    return True
def leaf(B):
    cn,rn,cx,rx,cz,rz=B
    xl=cx-rx;zl=cz-rz;nl=cn-rn; w=xl*xl*zl**4
    if 3*w>=2*U**6 or (2*U+43*nl)*w>2*U**7: return 'e'
    env={'n':(cn,rn,0,0,0),'x':(cx,0,rx,0,0),'z':(cz,0,0,rz,0)}
    if not ex(P0,env): return None
    if ex(PF,dict(env)): return 'a'
    if ex(PT,dict(env)): return 'b'
    return None
def child(B,ax,s):
    B=list(B); r=B[2*ax+1]//2; assert 2*r==B[2*ax+1]
    B[2*ax]+= r if s else -r; B[2*ax+1]=r; return tuple(B)
cnt={}
def build(B,sc):
    l=leaf(B)
    if l: cnt[l]=cnt.get(l,0)+1; return l
    ax=max(range(3),key=lambda i:B[2*i+1]*sc[i])
    cnt['s']=cnt.get('s',0)+1
    return ('nxz'[ax],build(child(B,ax,0),sc),build(child(B,ax,1),sc))
ROOT=(U//4,U//4,U//2,U//2,5*U//4,5*U//4)
if __name__=='__main__':
    import time;t=time.time()
    T=build(ROOT,(2,.5,2)); print(cnt,time.time()-t); pickle.dump(T,open('tree.pkl','wb'))
