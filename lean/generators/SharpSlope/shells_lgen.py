import re
from shells_ltree import P0,PF,PT
SYM={'add':'+','sub':'-','mul':'*'}
def nm(o): return {'δ':'del'}.get(o,o).replace("'","_")
inl=lambda o:o.startswith('t')
def expr(op,a,b,env):
    g=lambda u: env.get(u,u)
    if op in SYM: return f"({g(a)} {SYM[op]} {g(b)})"
    if op=='sq': return f"({g(a)} ^ 2)"
    if op=='inv': return f"({g(a)})⁻¹"
    if op=='sqrt': return f"(√{g(a)})"
    if op=='addc': return f"({g(b)} + (({a} : ℤ) : ℝ))"
    if op=='subc': return f"((({a} : ℤ) : ℝ) - {g(b)})"
    if op=='mulc': return f"((({a} : ℕ) : ℝ) * {g(b)})"
    if op=='divc': return f"({g(b)} / ((({a} : ℕ) : ℝ) + 1))"
env={'n':'n','x':'x','z':'z'}
fields=[];script=[];ctor=[];pos=0
def run(P,env,inall):
    global pos
    res=[]
    for i,(op,a,b,o) in enumerate(P):
        if op=='pos':
            pos+=1; res.append(f"0 < {env[a]}")
            script_l.append(f"obtain ⟨pos{pos}, hyp⟩ := hyp"); posn.append(f"pos{pos}")
            if not inall: fields.append((f"pos{pos}",f"0 < {env[a]}")); ctor.append(f"pos{pos}")
            continue
        e=expr(op,a,b,env)
        if inall or inl(o):
            env[o]=e; script_l.append(f"replace hyp := e_{op} hyp")
        else:
            v=nm(o)
            if sum(1 for q in P0[i+1:] if q[3]==o): v+='0'
            env[o]=v; names.append(v); fields.append((f"q_{v}",f"{v} = {e}"))
            script_l.append(f"obtain ⟨{v}, q_{v}, hyp⟩ := n_{op} hyp")
    return res
names=[];posn=[];script_l=[]
run(P0,env,False); s0=script_l
fields.append(None)
script_l=[];posn=[];r0=run(PF,dict(env),True); sF=script_l;pF=posn
script_l=[];posn=[];r1=run(PT,dict(env),True); sT=script_l;pT=posn
fields=[f for f in fields if f]
out='''/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6, the later steps: what the tests of `LaterCode` say on
real numbers. Each named intermediate value of the program `prog` is a field of `Vals`.
-/
import SharpSlope.LaterSound

namespace SharpSlope.Later

section steps
variable {a b : ℝ} {k : ℝ → Prop}
'''
for op,t in [(o,'a b') for o in SYM]+[(o,'a') for o in('sq','inv','sqrt')]+[('addc','m a'),('subc','m a'),('mulc','m a'),('divc','m a')]:
    pre={'addc':'(','subc':'(','mulc':'(','divc':'('}.get(op)
    arg={'addc':' {m : ℤ}','subc':' {m : ℤ}','mulc':' {m : ℕ}','divc':' {m : ℕ}'}.get(op,'')
    val={'add':'a + b','sub':'a - b','mul':'a * b','sq':'a ^ 2','inv':'a⁻¹','sqrt':'√a','addc':'a + m','subc':'m - a','mulc':'m * a','divc':'a / (m + 1)'}[op]
    out+=f"theorem e_{op}{arg} (h : rlOps.{op} {t} k) : k ({val}) := h\n"
    out+=f"theorem n_{op}{arg} (h : rlOps.{op} {t} k) : ∃ y, y = {val} ∧ k y := ⟨_, rfl, h⟩\n"
def wrap(s,ind='    ',w=116):
    ws=s.split(' ');L=[];c=''
    for t in ws:
        if len(c)+len(t)+1>w-(len(ind) if L else 2): L.append(c);c=t
        else: c=(c+' '+t) if c else t
    L.append(c); return ('\n'+ind).join(L)
out+="end steps\n\n/-- The named values of the program `prog` at `(n, x, z)`, and its tests. -/\nstructure Vals (fb : Bool) (n x z : ℝ) where\n  "+wrap('('+' '.join(names)+' : ℝ)')+'\n'
for f,t in fields: out+='  '+wrap(f"{f} : {t}")+'\n'
out+='  '+wrap(f"fin0 : fb = false → {r0[0]}")+'\n'
out+='  '+wrap("fin1 : fb = true → "+' ∧ '.join(r1))+'\n\n'
out+="set_option maxHeartbeats 800000 in\ntheorem vals {fb : Bool} {n x z : ℝ} (hyp : prog rlOps fb n x z) : Nonempty (Vals fb n x z) := by\n"
out+="  unfold prog at hyp\n"+''.join('  '+l+'\n' for l in s0)
c=', '.join(names+[f for f,_ in fields])
out+="  cases fb\n  · "+'\n    '.join(sF)+"\n    exact "+wrap(f"⟨⟨{c}, fun _ => {pF[0]}, fun h => absurd h (by simp)⟩⟩",'      ')+'\n'
out+="  · "+'\n    '.join(sT)+"\n    exact "+wrap(f"⟨⟨{c}, fun h => absurd h (by simp), fun _ => ⟨{', '.join(pT)}⟩⟩⟩",'      ')+'\n'
out+="\nend SharpSlope.Later\n"
open('R:/five-valent-volume-gap/lean/SharpSlope/LaterReal.lean','w',encoding='utf8').write(out)
