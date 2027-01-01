/-
Compactness of the finite operators in the half-strip, part 1: the operator `finiteOp` on the sites is the operator
`czZ` of `SquareRootGrowth/DiamGrid.lean` on arrays. The first pair here is the pair `(a₄, a₅)` there.
-/
import HalfStrip.DomainDefs
import SquareRootGrowth.DiamGrid

namespace HalfStrip

open VolumeGap UniformGap SquareRootGrowth.Diam Finset

/-- The spins in the order of `DiamGrid.lean`. -/
def spn (S o₂ o₃ o₄ o₅ : ℕ) : Spins := ⟨S, o₄, o₅, o₂, o₃⟩

/-- The source with the cell `(j, m)`; in `DiamGrid.lean` it has the indices `(j + 1, m + 1)`. -/
def srcP (S : ℕ) (p : ℕ × ℕ) : ℤ × ℤ := (2 * p.1 + 2 * p.2 + 2, S + 2 * p.1 - 2 * p.2)
/-- The output with the cell `(j, m)`. -/
def outP (S : ℕ) (p : ℕ × ℕ) : ℤ × ℤ := (2 * p.1 + 2 * p.2, S + 2 * p.1 - 2 * p.2)

lemma srcP_inj {S : ℕ} {p q : ℕ × ℕ} (h : srcP S p = srcP S q) : p = q := by
  simp only [srcP, Prod.mk.injEq] at h; ext <;> omega
lemma outP_inj {S : ℕ} {p q : ℕ × ℕ} (h : outP S p = outP S q) : p = q := by
  simp only [outP, Prod.mk.injEq] at h; ext <;> omega

/-- The array of a vector on the sources. -/
noncomputable def arr (c : Spins) (ξ : ℤ × ℤ → ℝ) (i l : ℕ) : ℝ :=
  if (i, l) ∈ nds c then √(Ds c.S i l) * ξ (srcP c.S (i - 1, l - 1)) else 0

lemma arr_on (c : Spins) (ξ : ℤ × ℤ → ℝ) : OnNds c (arr c ξ) := fun _ _ h => ite_eq_right h

section
variable {S o₂ o₃ o₄ o₅ : ℕ}

lemma fam_fit {m dn : ℕ} {lam : ℤ} (h : IsFamily m dn lam S o₂ o₃ o₄ o₅) : Fit (spn S o₂ o₃ o₄ o₅) := by
  obtain ⟨⟨h1, -⟩, h2, h3, h4, h5⟩ := h
  have h6 : (o₂ + o₃) % 2 = 0 := by
    rcases abs_cases ((o₂ : ℤ) - o₃) with h | h <;> omega
  refine ⟨h1, h6, ?_⟩
  simp only [spn]; omega

lemma src_mem (hc : Fit (spn S o₂ o₃ o₄ o₅)) (j m : ℕ) :
    srcP S (j, m) ∈ gridSite S o₂ o₃ o₄ o₅ ↔ (j + 1, m + 1) ∈ nds (spn S o₂ o₃ o₄ o₅) := by
  rw [mem_nds hc, mem_gridSite]
  obtain ⟨h1, h2, h3⟩ := hc
  simp only [spn, srcP] at *
  push_cast
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega
  · intro h; refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

lemma out_mem (hc : Fit (spn S o₂ o₃ o₄ o₅)) (j m : ℕ) :
    outP S (j, m) ∈ gridSite S o₂ o₃ o₄ o₅ ↔ (j, m) ∈ cls (spn S o₂ o₃ o₄ o₅) := by
  rw [mem_cls hc, mem_gridSite]
  obtain ⟨h1, h2, h3⟩ := hc
  simp only [spn, outP] at *
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro h; refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

lemma src_col (S : ℕ) (p : ℕ × ℕ) : isSource S (srcP S p) = true ∧ rowIndex S (srcP S p) = p.1 ∧
    colIndex S (srcP S p) = p.2 := by
  refine ⟨decide_eq_true ?_, ?_, ?_⟩ <;> simp only [rowIndex, colIndex, srcP] <;> omega

lemma out_col (S : ℕ) (p : ℕ × ℕ) : isSource S (outP S p) = false ∧ rowIndex S (outP S p) = p.1 ∧
    colIndex S (outP S p) = p.2 := by
  refine ⟨decide_eq_false ?_, ?_, ?_⟩ <;> simp only [rowIndex, colIndex, outP] <;> omega

lemma src_surj (hc : Fit (spn S o₂ o₃ o₄ o₅)) {q : ℤ × ℤ} (hq : q ∈ gridSite S o₂ o₃ o₄ o₅) (h : isSource S q = true) :
    srcP S (rowIndex S q, colIndex S q) = q := by
  rw [mem_gridSite] at hq
  obtain ⟨-, c1, c2⟩ := hc
  simp only [spn] at c1 c2
  simp only [isSource, decide_eq_true_eq] at h
  ext <;> simp only [srcP, rowIndex, colIndex] <;> omega

lemma out_surj (hc : Fit (spn S o₂ o₃ o₄ o₅)) {q : ℤ × ℤ} (hq : q ∈ gridSite S o₂ o₃ o₄ o₅) (h : isSource S q = false) :
    outP S (rowIndex S q, colIndex S q) = q := by
  rw [mem_gridSite] at hq
  obtain ⟨-, c1, c2⟩ := hc
  simp only [spn] at c1 c2
  simp only [isSource, decide_eq_false_iff_not] at h
  ext <;> simp only [outP, rowIndex, colIndex] <;> omega

/-- Sums over the sources. -/
lemma sum_src (hc : Fit (spn S o₂ o₃ o₄ o₅)) (f : ℤ × ℤ → ℝ) :
    ∑ q ∈ gridSite S o₂ o₃ o₄ o₅ with isSource S q = true, f q =
      ∑ p ∈ nds (spn S o₂ o₃ o₄ o₅), f (srcP S (p.1 - 1, p.2 - 1)) := by
  refine (sum_bij (fun p _ => srcP S (p.1 - 1, p.2 - 1)) ?_ ?_ ?_ fun _ _ => rfl).symm
  · rintro ⟨i, l⟩ hp
    obtain ⟨h1, h2, -⟩ := (mem_nds hc).1 hp
    refine mem_filter.2 ⟨(src_mem hc _ _).2 ?_, (src_col S _).1⟩
    rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
  · rintro ⟨i, l⟩ hp ⟨i', l'⟩ hp' h
    obtain ⟨h1, h2, -⟩ := (mem_nds hc).1 hp
    obtain ⟨h3, h4, -⟩ := (mem_nds hc).1 hp'
    have h5 := srcP_inj h
    rw [Prod.mk.injEq] at h5 ⊢
    omega
  · intro q hq
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    have h3 := src_surj hc h1 h2
    refine ⟨(rowIndex S q + 1, colIndex S q + 1), (src_mem hc _ _).1 (by rwa [h3]), ?_⟩
    simpa using h3

/-- Sums over the outputs. -/
lemma sum_out (hc : Fit (spn S o₂ o₃ o₄ o₅)) (f : ℤ × ℤ → ℝ) :
    ∑ q ∈ gridSite S o₂ o₃ o₄ o₅ with isSource S q = false, f q =
      ∑ p ∈ cls (spn S o₂ o₃ o₄ o₅), f (outP S p) := by
  refine (sum_bij (fun p _ => outP S p) (fun p hp => ?_) (fun _ _ _ _ h => outP_inj h) ?_ fun _ _ => rfl).symm
  · exact mem_filter.2 ⟨(out_mem hc _ _).2 hp, (out_col S _).1⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    have h3 := out_surj hc h1 h2
    exact ⟨_, (out_mem hc _ _).1 (by rwa [h3]), h3⟩

/-- `finiteOp` at an output is a mixed difference with the links of the grid. -/
lemma finiteOp_links {ξ : ℤ × ℤ → ℝ} {p : ℤ × ℤ} (hp : p ∈ gridSite S o₂ o₃ o₄ o₅) (hs : isSource S p = false) :
    finiteOp S o₂ o₃ o₄ o₅ ξ p =
      (gridX S o₂ o₃ (p.1 + 2, p.2) * ξ (p.1 + 2, p.2) + gridX S o₂ o₃ p * ξ (p.1 - 2, p.2)
        - gridD S o₄ o₅ (p.1, p.2 + 2) * ξ (p.1, p.2 + 2) - gridD S o₄ o₅ p * ξ (p.1, p.2 - 2)) / pairSum o₂ o₃ := by
  have hP : pairSum o₂ o₃ ≠ 0 := by unfold pairSum; positivity
  have e : ∀ q, (if p.2 = q.2 then (1 : ℝ) else -1) * gridEntry 2 2 S o₂ o₃ o₄ o₅ p q =
      linkKernel (fun p => 2 * gridX S o₂ o₃ p) (fun p => -(2 * gridD S o₄ o₅ p)) p q := by
    intro q
    unfold gridEntry linkKernel
    simp only [abs_two]
    split_ifs <;> first | (exfalso; omega) | ring
  have h0 : ∀ q, q ∉ (gridSite S o₂ o₃ o₄ o₅).filter (fun q => isSource S q = true) →
      linkKernel (fun p => 2 * gridX S o₂ o₃ p) (fun p => -(2 * gridD S o₄ o₅ p)) p q = 0 := by
    intro q hq
    by_cases h1 : q ∈ gridSite S o₂ o₃ o₄ o₅
    · refine linkKernel_eq_zero_of_colour (S : ℤ) ?_
      have h2 : ¬ isSource S q = true := fun h => hq (mem_filter.2 ⟨h1, h⟩)
      simp only [isSource, decide_eq_true_eq, decide_eq_false_iff_not] at h2 hs
      omega
    · rw [← e, gridEntry_closed hp h1, mul_zero]
  have h1 := sum_linkKernel_mul h0 ξ
  unfold finiteOp
  have h2 : ∀ q, (if p.2 = q.2 then (1 : ℝ) else -1) * gridEntry 2 2 S o₂ o₃ o₄ o₅ p q / (2 * pairSum o₂ o₃) * ξ q =
      linkKernel (fun p => 2 * gridX S o₂ o₃ p) (fun p => -(2 * gridD S o₄ o₅ p)) p q * ξ q / (2 * pairSum o₂ o₃) := by
    intro q; rw [e]; ring
  simp_rw [h2]
  rw [← sum_div, h1]
  unfold linkOp
  field_simp
  ring

/-- `D²` at a source and at an output. -/
lemma Dsq_src {j m : ℕ} (h : 2 * m + 1 ≤ S) :
    Spins.Dsq ⟨S, o₂, o₃, o₄, o₅⟩ (srcP S (j, m)) = Ds S (j + 1) (m + 1) := by
  unfold Ds
  rw [dd_swap]
  refine Dsq_of_coords ?_ ?_ ?_ <;> simp only [srcP] <;> omega

lemma Dsq_out {j m : ℕ} (h : 2 * m ≤ S) :
    Spins.Dsq ⟨S, o₂, o₃, o₄, o₅⟩ (outP S (j, m)) = Do S j m := by
  unfold Do
  rw [dd_swap]
  refine Dsq_of_coords ?_ ?_ ?_ <;> simp only [outP] <;> omega

lemma arr_succ (hc : Fit (spn S o₂ o₃ o₄ o₅)) (ξ : ℤ × ℤ → ℝ) {j m : ℕ} (h : srcP S (j, m) ∈ gridSite S o₂ o₃ o₄ o₅) :
    arr (spn S o₂ o₃ o₄ o₅) ξ (j + 1) (m + 1) = √(Ds S (j + 1) (m + 1)) * ξ (srcP S (j, m)) :=
  ite_eq_left ((src_mem hc j m).1 h)

lemma arr_zero (hc : Fit (spn S o₂ o₃ o₄ o₅)) (ξ : ℤ × ℤ → ℝ) (i l : ℕ) (h : i = 0 ∨ l = 0) :
    arr (spn S o₂ o₃ o₄ o₅) ξ i l = 0 :=
  arr_on _ _ _ _ fun hp => by have := (mem_nds hc).1 hp; omega

/-- **The operator on arrays**: `(A_a ξ)_p = D_p (Z w)_p / a`. -/
theorem finiteOp_arr (hc : Fit (spn S o₂ o₃ o₄ o₅)) (ξ : ℤ × ℤ → ℝ) {j m : ℕ} (h : (j, m) ∈ cls (spn S o₂ o₃ o₄ o₅)) :
    finiteOp S o₂ o₃ o₄ o₅ ξ (outP S (j, m)) =
      √(Do S j m) * czZ (spn S o₂ o₃ o₄ o₅) (arr (spn S o₂ o₃ o₄ o₅) ξ) j m / pairSum o₂ o₃ := by
  have hp := (out_mem hc j m).2 h
  have hm : 2 * m ≤ S := ((mem_cls hc).1 h).1
  rw [finiteOp_links hp (out_col S _).1]
  congr 1
  set w := arr (spn S o₂ o₃ o₄ o₅) ξ with hw
  have D1 := Dsq_out (o₂ := o₂) (o₃ := o₃) (o₄ := o₄) (o₅ := o₅) (j := j) hm
  have t1 : gridX S o₂ o₃ ((outP S (j, m)).1 + 2, (outP S (j, m)).2) * ξ ((outP S (j, m)).1 + 2, (outP S (j, m)).2) =
      √(Do S j m) * (xk (spn S o₂ o₃ o₄ o₅) ((j : ℝ) + m + 1) * w (j + 1) (m + 1)) := by
    have e : ((outP S (j, m)).1 + 2, (outP S (j, m)).2) = srcP S (j, m) := by ext <;> simp only [outP, srcP]
    rw [e]
    by_cases hq : srcP S (j, m) ∈ gridSite S o₂ o₃ o₄ o₅
    · have hm' : 2 * m + 1 ≤ S := by have := (mem_nds hc).1 ((src_mem hc _ _).1 hq); simp only [spn] at this; omega
      have g := gridX_eq_DZD (c := ⟨S, o₂, o₃, o₄, o₅⟩) (p := srcP S (j, m)) (q := outP S (j, m)) hq hp
        (by simp only [srcP, outP]) (by simp only [srcP, outP])
      rw [D1, Dsq_src hm'] at g
      have l : Spins.linkX ⟨S, o₂, o₃, o₄, o₅⟩ (srcP S (j, m)) = xk (spn S o₂ o₃ o₄ o₅) ((j : ℝ) + m + 1) := by
        unfold Spins.linkX xk el; simp only [srcP]
        rw [show Spins.a ⟨S, o₂, o₃, o₄, o₅⟩ = (spn S o₂ o₃ o₄ o₅).b from rfl,
          show Spins.m ⟨S, o₂, o₃, o₄, o₅⟩ = (spn S o₂ o₃ o₄ o₅).n from rfl]
        congr 2; push_cast; ring
      dsimp only at g
      rw [g, l, hw, arr_succ hc ξ hq]; ring
    · rw [gridX_eq_zero_of_mem_xor (a₄ := o₄) (a₅ := o₅) (by
        rw [show ((srcP S (j, m)).1 - 2, (srcP S (j, m)).2) = outP S (j, m) by ext <;> simp only [srcP, outP]; omega]; tauto),
        hw, arr_on _ _ _ _ (mt (src_mem hc j m).2 hq)]; ring
  have t2 : gridX S o₂ o₃ (outP S (j, m)) * ξ ((outP S (j, m)).1 - 2, (outP S (j, m)).2) =
      √(Do S j m) * (xk (spn S o₂ o₃ o₄ o₅) ((j : ℝ) + m) * w j m) := by
    by_cases hq : ((outP S (j, m)).1 - 2, (outP S (j, m)).2) ∈ gridSite S o₂ o₃ o₄ o₅
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by rw [mem_gridSite] at hq; simp only [outP] at hq; omega⟩
      obtain ⟨m, rfl⟩ : ∃ j', m = j' + 1 := ⟨m - 1, by rw [mem_gridSite] at hq; simp only [outP] at hq; omega⟩
      have e : ((outP S (j + 1, m + 1)).1 - 2, (outP S (j + 1, m + 1)).2) = srcP S (j, m) := by
        ext <;> simp only [outP, srcP] <;> push_cast <;> ring
      rw [e] at hq ⊢
      have g := gridX_eq_DZD (c := ⟨S, o₂, o₃, o₄, o₅⟩) (p := outP S (j + 1, m + 1)) (q := srcP S (j, m)) hp hq
        (by simp only [srcP, outP]; push_cast; ring) (by simp only [srcP, outP]; push_cast; ring)
      rw [D1, Dsq_src (by omega)] at g
      have l : Spins.linkX ⟨S, o₂, o₃, o₄, o₅⟩ (outP S (j + 1, m + 1)) =
          xk (spn S o₂ o₃ o₄ o₅) (((j + 1 : ℕ) : ℝ) + (m + 1 : ℕ)) := by
        unfold Spins.linkX xk el; simp only [outP]
        rw [show Spins.a ⟨S, o₂, o₃, o₄, o₅⟩ = (spn S o₂ o₃ o₄ o₅).b from rfl,
          show Spins.m ⟨S, o₂, o₃, o₄, o₅⟩ = (spn S o₂ o₃ o₄ o₅).n from rfl]
        congr 2; push_cast; ring
      dsimp only at g
      rw [g, l, hw, arr_succ hc ξ hq]; ring
    · have h0 : w j m = 0 := by
        rcases j with _ | j
        · exact arr_zero hc _ _ _ (.inl rfl)
        rcases m with _ | m
        · exact arr_zero hc _ _ _ (.inr rfl)
        refine arr_on _ _ _ _ fun hn => hq ?_
        have := (src_mem hc _ _).2 hn
        convert this using 1
        ext <;> simp only [outP, srcP] <;> push_cast <;> ring
      rw [gridX_eq_zero_of_mem_xor (a₄ := o₄) (a₅ := o₅) (by tauto), h0]; ring
  have t3 : gridD S o₄ o₅ ((outP S (j, m)).1, (outP S (j, m)).2 + 2) * ξ ((outP S (j, m)).1, (outP S (j, m)).2 + 2) =
      √(Do S j m) * (yl (spn S o₂ o₃ o₄ o₅) (ll S j m + 1) * w (j + 1) m) := by
    by_cases hq : ((outP S (j, m)).1, (outP S (j, m)).2 + 2) ∈ gridSite S o₂ o₃ o₄ o₅
    · obtain ⟨m, rfl⟩ : ∃ j', m = j' + 1 := ⟨m - 1, by rw [mem_gridSite] at hq; simp only [outP] at hq; omega⟩
      have e : ((outP S (j, m + 1)).1, (outP S (j, m + 1)).2 + 2) = srcP S (j, m) := by
        ext <;> simp only [outP, srcP] <;> push_cast <;> ring
      rw [e] at hq ⊢
      have g := gridD_eq_DZD (c := ⟨S, o₂, o₃, o₄, o₅⟩) (p := srcP S (j, m)) (q := outP S (j, m + 1)) hq hp
        (by simp only [srcP, outP]; push_cast; ring) (by simp only [srcP, outP]; push_cast; ring)
      rw [D1, Dsq_src (by omega)] at g
      have l : Spins.linkY ⟨S, o₂, o₃, o₄, o₅⟩ (srcP S (j, m)) = yl (spn S o₂ o₃ o₄ o₅) (ll S j (m + 1) + 1) := by
        unfold Spins.linkY yl ek ll; simp only [srcP]
        rw [show Spins.b ⟨S, o₂, o₃, o₄, o₅⟩ = (spn S o₂ o₃ o₄ o₅).a from rfl,
          show Spins.n ⟨S, o₂, o₃, o₄, o₅⟩ = (spn S o₂ o₃ o₄ o₅).m from rfl]
        congr 2; push_cast; ring
      dsimp only at g
      rw [g, l, hw, arr_succ hc ξ hq]; ring
    · have h0 : w (j + 1) m = 0 := by
        rcases m with _ | m
        · exact arr_zero hc _ _ _ (.inr rfl)
        refine arr_on _ _ _ _ fun hn => hq ?_
        have := (src_mem hc _ _).2 hn
        convert this using 1
        ext <;> simp only [outP, srcP] <;> push_cast <;> ring
      rw [gridD_eq_zero_of_mem_xor (a₂ := o₂) (a₃ := o₃) (by
        rw [show (((outP S (j, m)).1, (outP S (j, m)).2 + 2).1, ((outP S (j, m)).1, (outP S (j, m)).2 + 2).2 - 2) =
          outP S (j, m) by ext <;> simp only [outP]; omega]; tauto), h0]; ring
  have t4 : gridD S o₄ o₅ (outP S (j, m)) * ξ ((outP S (j, m)).1, (outP S (j, m)).2 - 2) =
      √(Do S j m) * (yl (spn S o₂ o₃ o₄ o₅) (ll S j m) * w j (m + 1)) := by
    by_cases hq : ((outP S (j, m)).1, (outP S (j, m)).2 - 2) ∈ gridSite S o₂ o₃ o₄ o₅
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by rw [mem_gridSite] at hq; simp only [outP] at hq; omega⟩
      have e : ((outP S (j + 1, m)).1, (outP S (j + 1, m)).2 - 2) = srcP S (j, m) := by
        ext <;> simp only [outP, srcP] <;> push_cast <;> ring
      rw [e] at hq ⊢
      have hm' : 2 * m + 1 ≤ S := by have := (mem_nds hc).1 ((src_mem hc _ _).1 hq); simp only [spn] at this; omega
      have g := gridD_eq_DZD (c := ⟨S, o₂, o₃, o₄, o₅⟩) (p := outP S (j + 1, m)) (q := srcP S (j, m)) hp hq
        (by simp only [srcP, outP]; push_cast; ring) (by simp only [srcP, outP]; push_cast; ring)
      rw [D1, Dsq_src hm'] at g
      have l : Spins.linkY ⟨S, o₂, o₃, o₄, o₅⟩ (outP S (j + 1, m)) = yl (spn S o₂ o₃ o₄ o₅) (ll S (j + 1) m) := by
        unfold Spins.linkY yl ek ll; simp only [outP]
        rw [show Spins.b ⟨S, o₂, o₃, o₄, o₅⟩ = (spn S o₂ o₃ o₄ o₅).a from rfl,
          show Spins.n ⟨S, o₂, o₃, o₄, o₅⟩ = (spn S o₂ o₃ o₄ o₅).m from rfl]
        congr 2; push_cast; ring
      dsimp only at g
      rw [g, l, hw, arr_succ hc ξ hq]; ring
    · have h0 : w j (m + 1) = 0 := by
        rcases j with _ | j
        · exact arr_zero hc _ _ _ (.inl rfl)
        refine arr_on _ _ _ _ fun hn => hq ?_
        have := (src_mem hc _ _).2 hn
        convert this using 1
        ext <;> simp only [outP, srcP] <;> push_cast <;> ring
      rw [gridD_eq_zero_of_mem_xor (a₂ := o₂) (a₃ := o₃) (by tauto), h0]; ring
  rw [t1, t2, t3, t4]
  unfold czZ
  rw [show (spn S o₂ o₃ o₄ o₅).S = S from rfl]
  ring

end

end HalfStrip
