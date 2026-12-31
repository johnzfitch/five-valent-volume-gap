import re
exec(open("blk_gen.py",encoding="utf8").read().split("NF=int")[0])
t=(6,6,6); R=T[t]; k=9
hd='''/-
"The Volume Gap at Five-Valent Vertices", Appendix G, three bounded legs: certificates checked in the kernel, part %d
(the legs `(6, 6, 6)`, %s rays). The tables were found by a program.
-/
import VolumeGap.BoundedLegsCode

set_option Elab.async false

namespace VolumeGap
'''
s1=hd%(1,"the first nine")+'''
/-- The chains `T` belong to the rays `M', M' + 2, …`. -/
def blkPart (a b c : Nat) (T : List (List Nat)) : Nat → Bool :=
  List.rec (fun _ => true) (fun l _ ih M' =>
    and (blkChain a b c M' l (Bool.rec 3 (Nat.sub M' 30) (Nat.ble 33 M'))) (blkF (Nat.add M' 2) ih)) T

def blkTab666a : List (List Nat) := [
'''+wrap(", ".join(map(str,R[:k])))+''']

theorem blk666a : blkPart 6 6 6 blkTab666a 14 = true := by decide +kernel

end VolumeGap
'''
s2=hd%(11,"the last ten")+"\ndef blkTab666b : List (List Nat) := [\n"+wrap(", ".join(map(str,R[k:])))+''']

theorem blk666b : blkRays 6 6 6 blkTab666b %d = true := by decide +kernel

end VolumeGap
'''%(14+2*k)
open("VolumeGap/BoundedLegsKernel1.lean","w",encoding="utf8",newline="\n").write(s1)
open("VolumeGap/BoundedLegsKernel11.lean","w",encoding="utf8",newline="\n").write(s2)
p='VolumeGap/BoundedLegsKernel.lean'
s=open(p,encoding='utf8').read()
def Rp(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
Rp("import VolumeGap.BoundedLegsKernel10\n","import VolumeGap.BoundedLegsKernel10\nimport VolumeGap.BoundedLegsKernel11\n")
Rp("`BoundedLegsKernel10` are","`BoundedLegsKernel11` are")
Rp("hpar l _ h3 S d h4 h1 hd","hpar l _ (show blkChain a b c M' l _ = true from h3) S d h4 h1 hd")
Rp("/-- All legs at least `2` and the first three in order. -/","""lemma blkRays_append {a b c : ℕ} (T' : List (List ℕ)) : ∀ (T : List (List ℕ)) (M0 : ℕ), blkPart a b c T M0 = true →
    blkRays a b c T' (M0 + 2 * T.length) = true → blkRays a b c (T ++ T') M0 = true
  | [], _, _, h => h
  | l :: T, M0, h, h' => by
    unfold blkPart at h
    simp only [blkF_eq] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    refine (Bool.and_eq_true _ _).mpr ⟨h1, ?_⟩
    change blkF (M0 + 2) (blkRays a b c (T ++ T')) = true
    rw [blkF_eq]
    refine blkRays_append T' T (M0 + 2) h2 ?_
    rw [List.length_cons] at h'
    rwa [show M0 + 2 + 2 * T.length = M0 + 2 * (T.length + 1) by ring]

lemma blk666 : blkTriple 6 6 6 (blkTab666a ++ blkTab666b) = true :=
  (Bool.and_eq_true _ _).mpr ⟨by decide +kernel, blkRays_append _ _ 14 blk666a blk666b⟩

/-- All legs at least `2` and the first three in order. -/""")
Rp("/-! ### The soundness of the tables -/","""lemma blk_perm34 {S a b c d : ℕ} {g : ℝ} (h : GapAtLeast (gridMatrix 2 2 S a b d c) g) :
    GapAtLeast (gridMatrix 2 2 S a b c d) g :=
  (gap_perm S ![a, b, c, d] (Equiv.swap 2 3) g).1 h

/-! ### The soundness of the tables -/""")
a=s.index("lemma blk_one {"); b=s.index("/-! ### The finite calculation -/")
s=s[:a]+"""lemma blk_one_sorted {w x y z : ℕ} (hw : 1 ≤ w) (h1 : w ≤ x) (h2 : x ≤ y) (h3 : y ≤ z) :
    GapAtLeast (gridMatrix 2 2 1 w x y z) 4.5579607 := by
  refine blk_perm34 (blk_perm23 ?_)
  by_cases hz : gridMatrix 2 2 1 w z x y = 0
  · exact gapAtLeast_of_eq_zero (fun p q => by rw [hz]; rfl) _
  have hpar : (1 + w + z + x + y) % 2 = 0 := by
    by_contra hp
    refine hz ?_
    ext p q
    exfalso
    have := mem_gridSite.1 p.2
    omega
  exact (gapAtLeast_iff_le_qmin hz gridMatrix_isHermitian).2
    (blk_const.trans (SharpHalfGap.sharp_gap_all hw h1 h2 h3 hpar hz).1)

lemma blk_one {a : Fin 4 → ℕ} (ha : ∀ i, 1 ≤ a i) :
    GapAtLeast (gridMatrix 2 2 1 (a 0) (a 1) (a 2) (a 3)) 4.5579607 := by
  have hm : Monotone (a ∘ Tuple.sort a) := Tuple.monotone_sort a
  exact (gap_perm 1 a (Tuple.sort a) _).1 (blk_one_sorted (ha _) (hm (by decide)) (hm (by decide)) (hm (by decide)))

"""+s[b:]
Rp("""  · refine fun μ hμ h0 => le_trans ?_ (ladder_gap hS2 hpos h1 μ hμ h0)
""","""  · have h := ladder_gap hS2 hpos h1
    change GapAtLeast (gridMatrix 2 2 S a b c d) _ at h
    refine fun μ hμ h0 => le_trans ?_ (h μ hμ h0)
""")
open(p,'w',encoding='utf8').write(s)
