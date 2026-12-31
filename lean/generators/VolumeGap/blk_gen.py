import sys,itertools
import pickle
from blk_f import params,perms
plan=pickle.load(open("plan2.pkl","rb"))
T={}
cost={}
for t0 in itertools.combinations_with_replacement(range(2,7),3):
    rows=[];co=0
    for M in range(-sum(t0),sum(t0)+1,2):
        rows.append([p+4*tau+8*S1+2048*e for p,tau,S1,e in plan[(t0,M)]])
        for p,tau,S1,e in plan[(t0,M)]:
            P=params(perms(t0)[p],M); W=P[5]; co+=2+.33*W*(P[2]+1)*(1+W/7)
    T[t0]=rows;cost[t0]=co
def wrap(x,ind="  "):
    out=[];line=ind
    for tok in x.replace(", ",",\x00").split("\x00"):
        t=tok.rstrip()
        if len(line)+len(t)+1>112: out.append(line.rstrip()); line=ind
        line+=t+" "
    out.append(line.rstrip()); return "\n".join(out)
NF=int(sys.argv[1]) if len(sys.argv)>1 else 6
bins=[[] for _ in range(NF)];load=[0]*NF
for t in sorted(T,key=lambda t:-cost[t]):
    i=load.index(min(load)); bins[i].append(t); load[i]+=cost[t]
print([round(l/1000,1) for l in load],[len(b) for b in bins])
name=lambda t:"%d%d%d"%t
for i,b in enumerate(bins,1):
    s='''/-
"The Volume Gap at Five-Valent Vertices", Appendix G, three bounded legs: certificates checked in the kernel, part %d.
The tables were found by a program; `blkTriple` checks them.
-/
import VolumeGap.BoundedLegsCode

set_option Elab.async false

namespace VolumeGap
'''%i
    for t in sorted(b):
        s+="\ndef blkTab%s : List (List Nat) := [\n"%name(t)+wrap(", ".join(str(r) for r in T[t]))+"]\n"
        s+="\ntheorem blk%s : blkTriple %d %d %d blkTab%s = true := by decide +kernel\n"%(name(t),*t,name(t))
    s+="\nend VolumeGap\n"
    open("VolumeGap/BoundedLegsKernel%d.lean"%i,"w",encoding="utf8",newline="\n").write(s)
