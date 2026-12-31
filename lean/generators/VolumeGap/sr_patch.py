import re,sys,collections
force=set(map(int,sys.argv[1:])); sys.argv=['x']
src=open('sr_gen.py').read()
exec(src.split("tot=0;files")[0])
m2=lambda S,x: mem(S,x)+0.022*x[2]
done={int(l.split()[0]):int(l.split()[6]) for l in open('log/all.txt')}
import subprocess
run=set(map(int,re.findall(r'SmallRangeKernel(\d+)\.lean',subprocess.run(['pwsh','-NoProfile','-Command',"(Get-CimInstance Win32_Process -Filter \"Name='lean.exe'\").CommandLine"],capture_output=True,text=True).stdout)))
print('running',run)
def split(S,b):
    t,a,n,u,m=b;x=cells(S,t,a,n,u,m)
    if m2(S,x)<=3500 or (m==1 and n==1): return [b]
    if m>1:
        k=min(range(1,m),key=lambda k:abs(m2(S,cells(S,t,a,n,u,k))-m2(S,cells(S,t,a,n,u+k,m-k))))
        return split(S,(t,a,n,u,k))+split(S,(t,a,n,u+k,m-k))
    return split(S,(t,a,n//2,u,m))+split(S,(t,a+n//2,n-n//2,u,m))
for i in range(1,84):
    if (i in done and i not in force) or i in run: continue
    p=V+f"SmallRangeKernel{i}.lean"; s=open(p,encoding='utf8').read()
    f=[tuple(map(int,z)) for z in re.findall(r"block (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) =",s)]
    g=[(S,e)+c for S,e,*b in f for c in split(S,tuple(b))]
    if len(g)==len(f): continue
    o=s[:s.index("theorem k")];by=collections.OrderedDict()
    for k,(S,e,*b) in enumerate(g):
        o+=f"theorem k{i}_{k+1} : block {S} {e} {' '.join(map(str,b))} = true := by decide +kernel\n"; by.setdefault((S,e),[]).append((k+1,b))
    def wrap(ys,sep):
        line="";out=[]
        for y in ys:
            if len(line)+len(y)>110: out.append(line);line=""
            line+=(sep if line else "")+y
        return out+[line]
    for (S,e),L in by.items():
        o+=f"\n/-- The blocks of `S = {S}` in this part. -/\ndef l{i}_{S} : List (Nat × Nat × Nat × Nat × Nat) :=\n  ["+",\n   ".join(wrap(["("+", ".join(map(str,b))+")" for _,b in L],", "))+"]\n"
        o+=f"\ntheorem o{i}_{S} : Ok {S} {e} l{i}_{S} :=\n  "+" <|\n  ".join(wrap([f".cons k{i}_{k}" for k,_ in L]+[".nil"]," <| "))+"\n"
    o+="\nend VolumeGap.SmallRange\n"
    open(p,'w',encoding='utf8',newline='\n').write(o); print(i,len(f),len(g))
