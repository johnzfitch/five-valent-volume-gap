import collections,os,sys,json
D=''
V='R:/five-valent-volume-gap/lean/VolumeGap/'
C=collections.defaultdict(lambda:(0,0,0))
for l in open(D+'cells.txt'):
    S,t,a,u,r,p,d=map(int,map(float,l.split())); C[S,t,a,u]=(r,p,d)
eS=lambda S:4 if S<=8 else 5 if S<=12 else 6 if S<=19 else 7 if S<=28 else 8

from functools import lru_cache
@lru_cache(None)
def pre(S,t,a):
    P=[(0,0,0)]
    for u in range(0,39):
        r=C[S,t,a,u] if u>=a else (0,0,0)
        P.append(tuple(x+y for x,y in zip(P[-1],r)))
    return P
def cells(S,t,a0,n,u0,m):
    x=[0,0,0]
    for a in range(a0,a0+n):
        P=pre(S,t,a)
        for k in range(3): x[k]+=P[u0+m][k]-P[u0][k]
    return x
def bc(S,t,a,n,u,m,x):
    w=(S+1)//2; nt=sum((40-y)//2 for y in range(a,a+n)); nf=sum((40-y)//2 for y in range(u,u+m))
    return ((38+3*w)*x[1]+12*x[2])*1e-6+0.0007*w*(nt+nf)+0.03+x[0]*0.0006+nt*nf*0.00004
def mem(S,x): return 1.0*(12+5.9*((S+1)//2))*x[1]/1024+0.13*x[0]+300
LIM=3000
def strip(S,t,a,n):
    out=[];u=a;c=0
    while u<=38:
        m=1;x=cells(S,t,a,n,u,1)
        if mem(S,x)>LIM and n>1: return None
        while u+m<=38:
            y=cells(S,t,a,n,u,m+1)
            if mem(S,y)>LIM: break
            m+=1;x=y
        k=bc(S,t,a,n,u,m,x);c+=k
        out.append((t,a,n,u,m,x,k));u+=m
    return c,out
B=collections.defaultdict(list)
for S in range(6,39):
  for t in ([0] if S%2==0 else [0,1]):
    best={39:(0,[])}
    for a in range(38,1,-1):
        b=None
        for n in range(1,40-a):
            r=strip(S,t,a,n)
            if r is None: break
            c=r[0]+best[a+n][0]
            if b is None or c<b[0]: b=(c,r[1]+best[a+n][1])
        best[a]=b
    B[S]+=best[2][1]
tot=0;files=[];cur=[];ct=0
for S in B:
    for b in B[S]:
        c=b[6];tot+=c
        if cur and ct+c>75: files.append(cur);cur=[];ct=0
        cur.append((S,)+b[:5]);ct+=c
files.append(cur)
print('blocks',sum(map(len,B.values())),'est min',tot/60,'files',len(files),'max mem',max(mem(S,b[5]) for S in B for b in B[S]),'maxcost',max(b[6] for S in B for b in B[S]))
if len(sys.argv)>1:
    chunks=collections.defaultdict(list)
    for i,f in enumerate(files):
        s=f'''/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part {i+1}.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

'''
        by=collections.OrderedDict()
        for k,(S,t,a,n,u,m) in enumerate(f):
            s+=f"theorem k{i+1}_{k+1} : block {S} {eS(S)} {t} {a} {n} {u} {m} = true := by decide +kernel\n"
            by.setdefault(S,[]).append((k+1,(t,a,n,u,m)))
        for S,L in by.items():
            s+=f"\n/-- The blocks of `S = {S}` in this part. -/\ndef l{i+1}_{S} : List (Nat × Nat × Nat × Nat × Nat) :=\n  ["
            line="";out=[]
            for x in L:
                y="("+", ".join(map(str,x[1]))+")"
                if len(line)+len(y)>110: out.append(line);line=""
                line+=(", " if line else "")+y
            out.append(line); s+=",\n   ".join(out)+"]\n"
            s+=f"\ntheorem o{i+1}_{S} : Ok {S} {eS(S)} l{i+1}_{S} :=\n  "
            tm=[f".cons k{i+1}_{x[0]}" for x in L]; line="";out=[]
            for y in tm:
                if len(line)+len(y)>110: out.append(line);line=""
                line+=y+" <| "
            out.append(line+".nil")
            s+="\n  ".join(o.rstrip() for o in out)+"\n"
            chunks[S].append(i+1)
        s+="\nend VolumeGap.SmallRange\n"
        open(V+f"SmallRangeKernel{i+1}.lean",'w',encoding='utf8',newline='\n').write(s)
    json.dump({'n':len(files),'chunks':chunks,'e':{S:eS(S) for S in B}},open(D+'chunks.json','w'))
