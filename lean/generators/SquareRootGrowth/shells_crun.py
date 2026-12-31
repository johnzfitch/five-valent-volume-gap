import pickle,re
from shells_cgen import ZK,U,lcm
D='R:/five-valent-volume-gap/lean/SquareRootGrowth/'
B=pickle.load(open('certB.pkl','rb'));L=lcm(*range(1,47));n=len(ZK)-1
G=[(0,5),(5,10),(10,18)]
for f,(a,b) in enumerate(G):
    o=f'''/-
"Square-root growth in the five-spin crossover", Section 9: the runs of the program, part {f+1} of 3 (generated). Each
statement is one evaluation by the kernel.
-/
import SquareRootGrowth.CertCode
import SquareRootGrowth.CertTab1
import SquareRootGrowth.CertTab2
import SquareRootGrowth.CertTab3
import SquareRootGrowth.CertTab4

namespace SquareRootGrowth.Cert

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

'''
    for c in range(a,b):
        h=ZK[c+1]-ZK[c]
        o+=f'theorem run{c} : cell {U} {ZK[c]} {h} {L}\n    {B[c][0]}\n    {B[c][1]}\n    tab{c} = true := by decide +kernel\n'
        o+=f'theorem join{c} : jn {ZK[c]-ZK[c-1] if c else 1} {h} {f"tab{c-1}" if c else "[]"} tab{c} = true := by decide +kernel\n'
        o+=f'theorem len{c} : tab{c}.length ≤ 72 := by decide +kernel\n'
    if b==n: o+=f'theorem top : jz tab{n-1} = true := by decide +kernel\n'
    open(D+f'CertRun{f+1}.lean','w',encoding='utf8').write(o+'\nend SquareRootGrowth.Cert\n')
o='''/-
"Square-root growth in the five-spin crossover", Section 9: **the trial certificate**, checked by the kernel.
-/
import SquareRootGrowth.CertNorm
import SquareRootGrowth.CertRun1
import SquareRootGrowth.CertRun2
import SquareRootGrowth.CertRun3

namespace SquareRootGrowth

namespace Cert

'''
for c in range(n):
    o+=f'def cl{c} : Cl := ⟨{ZK[c]}, {ZK[c+1]-ZK[c]},\n  {B[c][0]},\n  {B[c][1]}, tab{c}⟩\n'
o+='\n/-- the cells in descending order -/\ndef cells : List Cl := ['+', '.join(f'cl{c}' for c in range(n-2,-1,-1))+']\n\n'
for c in range(n):
    l='['+', '.join(f'cl{k}' for k in range(c,-1,-1))+']'
    prev='trivial' if c==0 else f'ch{c-1}'
    o+=f'theorem ch{c} : Ch {ZK[c+1]} {l} :=\n  ⟨by decide, by decide, rfl, {prev}, jn_sound _ _ join{c}⟩\n'
o+=f'''
theorem good : ∀ d ∈ cl{n-1} :: cells, Good {U} {L} 72 d := by
  simp only [cells, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨{', '.join(f'⟨run{c}, len{c}⟩' for c in range(n-1,-1,-1))}⟩

theorem low : ∀ d ∈ cl{n-1} :: cells, {ZK[0]} ≤ d.a := by
  simp only [cells, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨{', '.join(['?_']*n)}⟩ <;> decide

theorem eM_val : eM (cl{n-1} :: cells) = {sum((ZK[c+1]-ZK[c])*B[c][0] for c in range(n))} := by
  simp only [cells, eM, {', '.join(f'cl{c}' for c in range(n))}]
  norm_num

theorem eK_le : eK (cl{n-1} :: cells) ≤ {int(sum(B[c][1]/(ZK[c+1]-ZK[c]) for c in range(n))*(1+1e-6))} := by
  simp only [cells, eK, {', '.join(f'cl{c}' for c in range(n))}]
  norm_num

end Cert

/-- **The proof computation of Section 9**: the quotient of the trial function is below `3.137237`. -/
theorem trialCertificate : TrialCertificate := by
  refine Cert.certificate (U := {U}) (l := {L}) (N := 72) (z₀ := {ZK[0]}) (by norm_num) (by norm_num) (by norm_num)
    Cert.ch{n-1} (Cert.jz_sound _ Cert.top) Cert.low Cert.good ?_ ?_
  · change 0 < Cert.eM (Cert.cl{n-1} :: Cert.cells)
    rw [Cert.eM_val]; norm_num
  · change 4 * (Cert.eK (Cert.cl{n-1} :: Cert.cells) / _) < _ * Cert.eM (Cert.cl{n-1} :: Cert.cells)
    rw [Cert.eM_val]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right Cert.eK_le (by positivity)) (by norm_num)) ?_
    norm_num

end SquareRootGrowth
'''
import textwrap
o='\n'.join(x if len(x)<=120 or x.startswith('  ') and x.strip().rstrip(',').isdigit() else '\n    '.join(textwrap.wrap(x,114,drop_whitespace=True,break_long_words=False,break_on_hyphens=False)) if not x.startswith(' ') else '\n'.join(textwrap.wrap(x.lstrip(),116,initial_indent=x[:len(x)-len(x.lstrip())],subsequent_indent='    ',break_long_words=False,break_on_hyphens=False)) for x in o.split('\n'))
open(D+'CertCheck.lean','w',encoding='utf8').write(o)
