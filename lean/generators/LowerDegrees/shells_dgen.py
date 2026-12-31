import pickle,re
R=pickle.load(open('lowR.pkl','rb'))
D='R:/five-valent-volume-gap/lean/LowerDegrees/'
s=open(D+'DiskTab.lean',encoding='utf8').read()
y=[int(a) for a in re.search(r'yTab : List Nat := \[(.*?)\]',s,re.S)[1].split(',')]
def Dt(N,s):
    c=1;o=[]
    for j in range(N+1):
        o.append(((2*j+1)*c<<s)>>(2*j)); c=c*(4*j+2)//(j+1)
    return o
d=Dt(192,44)
pen=sum(sum((d[j]+1)*y[j+l] for j in range(193-l))**2 for l in range(193))
P=[(512,512*(k+1)-1) for k in range(16)]+[(1,8192)]
C=[sum(R[i+1-n:i+1]) for n,i in P]
for f,(a,b) in enumerate([(0,6),(6,12),(12,17)]):
    o=f'''/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the rows of the lower certificate, part {f+1} of 3
(generated). Each statement is one evaluation by the kernel.
-/
import LowerDegrees.DiskCode
import LowerDegrees.DiskTab

namespace LowerDegrees.Disk

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

'''
    for k in range(a,b):
        n,i=P[k]
        o+=f"theorem low{k+1} : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 {n} {i}\n    {C[k]} = true := by decide +kernel\n"
    if f==2: o+=f"theorem lowLast : lowPen (2 ^ 96) (2 ^ 44) yTab 192\n    {pen} = true := by decide +kernel\n"
    open(D+f'DiskKernelLow{f+1}.lean','w',encoding='utf8').write(o+"\nend LowerDegrees.Disk\n")
tot=2*sum(y)/2**32-sum(C)/2**152-2*pen/(3*8194)/2**152
print(tot)
o='''/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the lower certificate, `lower_certificate`.
-/
import LowerDegrees.DiskLow
import LowerDegrees.DiskKernelLow1
import LowerDegrees.DiskKernelLow2
import LowerDegrees.DiskKernelLow3

namespace LowerDegrees.Disk

open Finset

/-- the dual vector as a function -/
def yQ (j : ℕ) : ℚ := (yTab.getD j 0 : ℚ) / (2 ^ 32 : ℕ)

theorem yTab_sum : ∑ j ∈ range (192 + 1), yTab.getD j 0 = '''+str(sum(y))+''' := by decide +kernel

theorem piece {n i c : ℕ} (hn : n ≤ i + 1) (h : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 n i c = true) :
    ∑ r ∈ Ico (i + 1 - n) (i + 1), rowQ 192 yQ r ≤ c / 2 ^ 152 := by
  have h1 := lowPiece_sound (T := 2 ^ 32) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by rw [yTab_sum]; norm_num) hn h
  rw [← sum_mul] at h1
  have h2 : (((2 ^ 44 : ℕ) : ℚ) * ((2 ^ 32 : ℕ) : ℚ)) ^ 2 = 2 ^ 152 := by norm_num
  rw [h2] at h1
  rw [le_div_iff₀ (by norm_num)]
  exact h1

theorem lower_certificate : 2471 / 1000 < certLower 192 8192 yQ := by
  have hp := lowPen_sound (T := 2 ^ 32) (by norm_num) (by decide +kernel) (by norm_num)
    (by rw [yTab_sum]; norm_num) lowLast
  have hp : ∑ l ∈ range (192 + 1), (∑ j ∈ range (192 - l + 1), certD j * |yQ (j + l)|) ^ 2 ≤
      '''+str(pen)+''' / 2 ^ 152 := by
    have h2 : (((2 ^ 44 : ℕ) : ℚ) * ((2 ^ 32 : ℕ) : ℚ)) ^ 2 = 2 ^ 152 := by norm_num
    rw [h2, ← le_div_iff₀ (by norm_num)] at hp
    exact_mod_cast hp
  have hy : ∑ j ∈ range (192 + 1), yQ j = '''+str(sum(y))+''' / 2 ^ 32 := by
    unfold yQ
    rw [← sum_div, ← Nat.cast_sum, yTab_sum]; norm_num
  have hr : ∑ i ∈ range (8192 + 1), rowQ 192 yQ i ≤ '''+str(sum(C))+''' / 2 ^ 152 := by
    rw [range_eq_Ico]
'''
for k in range(16,0,-1):
    o+=f"    rw [← sum_Ico_consecutive _ (Nat.zero_le {512*k}) (by norm_num)]\n"
for k in range(17):
    n,i=P[k]
    o+=f"    have h{k+1} := piece (by norm_num) low{k+1}\n"
o+="    norm_num only at "+' '.join(f'h{k+1}' for k in range(17))+" ⊢\n    linarith\n"
o+='''  unfold certLower
  rw [hy]
  change _ < _ - ∑ i ∈ range (8192 + 1), rowQ 192 yQ i - _
  have h2 := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℚ) ≤ 2 / (3 * (((8192 : ℕ) : ℚ) + 2)))
  refine lt_of_lt_of_le ?_ (sub_le_sub (sub_le_sub_left hr _) h2)
  norm_num

end LowerDegrees.Disk
'''
open(D+'DiskLower.lean','w',encoding='utf8').write(o)
