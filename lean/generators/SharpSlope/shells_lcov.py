import pickle,sys
from shells_ltree import child,ROOT
T=pickle.load(open('tree.pkl','rb'))
def w(t): return {'a':1,'b':1.15,'e':.03}[t] if isinstance(t,str) else w(t[1])+w(t[2])+.01
def s(t): return '.'+t if isinstance(t,str) else f".{t[0]} {q(t[1])} {q(t[2])}"
def q(t): return s(t) if isinstance(t,str) else '('+s(t)+')'
LIM=float(sys.argv[1]);NF=int(sys.argv[2])
P=[];M=[]
def piece(t,B):
    if w(t)<=LIM or isinstance(t,str):
        P.append((t,B)); return f"p{len(P)}"
    ax='nxz'.index(t[0])
    l=piece(t[1],child(B,ax,0)); r=piece(t[2],child(B,ax,1))
    M.append((B,f"Ok.{t[0]} {l} {r} (by decide)")); return f"m{len(M)}"
top=piece(T,ROOT)
print(len(P),[round(w(t)) for t,_ in P])
def wrap(x,ind,wd=116):
    L=[];c=''
    for t in x.split(' '):
        if len(c)+len(t)+1>wd-len(ind): L.append(c);c=t
        else: c=(c+' '+t) if c else t
    return ('\n'+ind).join(L+[c])
D='R:/five-valent-volume-gap/lean/SharpSlope/'
tot=sum(w(t) for t,_ in P);acc=0;files=[[] for _ in range(NF)]
for i,(t,B) in enumerate(P):
    files[min(NF-1,int(acc/tot*NF))].append(i); acc+=w(t)
for k,fl in enumerate(files):
    o=f'''/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6, the later steps: the boxes, part {k+1} of {NF} (generated).
Each statement is one evaluation of the checker `chk` by the kernel.
-/
import SharpSlope.LaterCover

namespace SharpSlope.Later

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

'''
    for i in fl:
        t,B=P[i]
        o+=f"theorem p{i+1} : Ok {' '.join(map(str,B))} := chk_sound\n  {wrap(q(t),'  ')} (by decide +kernel)\n"
    open(D+f'LaterKernel{k+1}.lean','w',encoding='utf8').write(o+"\nend SharpSlope.Later\n")
o='''/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6: the second interval check, `LaterStepsCheck`.
-/
'''+''.join(f"import SharpSlope.LaterKernel{k+1}\n" for k in range(NF))+f'''
namespace SharpSlope

namespace Later
{''.join(f"theorem m{i+1} : Ok {' '.join(map(str,B))} := {p}"+chr(10) for i,(B,p) in enumerate(M))}end Later

/-- **The second interval check of Section 6.** -/
theorem laterStepsCheck : LaterStepsCheck := Later.of_root Later.{top}

end SharpSlope
'''
open(D+'LaterCheck.lean','w',encoding='utf8').write(o)
