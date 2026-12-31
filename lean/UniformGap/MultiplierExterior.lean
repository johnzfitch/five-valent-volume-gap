/-
"A Uniform Volume Gap at Equal Weights", Section 2.3, equation (7): the exterior outputs contribute
nonpositive terms and are dropped.
-/
import UniformGap.MultiplierLattice

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

lemma src_iff {p : ℤ × ℤ} : p ∈ c.src ↔ p ∈ c.sites ∧ ¬ (p.1 + p.2 - c.S) / 2 % 2 = 0 := by
  unfold Spins.src gridColour
  rw [mem_filter, decide_eq_false_iff_not]

lemma tgt_iff {p : ℤ × ℤ} : p ∈ c.tgt ↔ p ∈ c.sites ∧ (p.1 + p.2 - c.S) / 2 % 2 = 0 := by
  unfold Spins.tgt gridColour
  rw [mem_filter, decide_eq_true_iff]

lemma src_subset : c.src ⊆ c.sites := filter_subset _ _
lemma tgt_subset : c.tgt ⊆ c.sites := filter_subset _ _

lemma sites_iff {p : ℤ × ℤ} : p ∈ c.sites ↔
      ((c.a₂ : ℤ) - c.a₃ ≤ p.1 ∧ (c.a₃ : ℤ) - c.a₂ ≤ p.1 ∧ p.1 ≤ c.a₂ + c.a₃ ∧
        (p.1 - c.a₂ - c.a₃) % 2 = 0) ∧
      ((c.a₄ : ℤ) - c.a₅ ≤ p.2 ∧ (c.a₅ : ℤ) - c.a₄ ≤ p.2 ∧ p.2 ≤ c.a₄ + c.a₅ ∧
        (p.2 - c.a₄ - c.a₅) % 2 = 0) ∧
      p.1 - p.2 ≤ c.S ∧ p.2 - p.1 ≤ c.S ∧ (c.S : ℤ) ≤ p.1 + p.2 ∧ (p.1 + p.2 - c.S) % 2 = 0 :=
  mem_gridSite

lemma lx_eq (i : ℤ) : c.lx i = √(pairLinkSq c.a₂ c.a₃ ((i : ℝ) / 2)) := by
  rw [pairLinkSq_eq_linkSq]; rfl

lemma ly_eq (i : ℤ) : c.ly i = √(pairLinkSq c.a₄ c.a₅ ((i : ℝ) / 2)) := by
  rw [pairLinkSq_eq_linkSq]; rfl

lemma lx_nonneg (i : ℤ) : 0 ≤ c.lx i := Real.sqrt_nonneg _
lemma ly_nonneg (i : ℤ) : 0 ≤ c.ly i := Real.sqrt_nonneg _

lemma lx_eq_zero {i : ℤ} (h : i = (c.a₂ : ℤ) - c.a₃ ∨ i = (c.a₃ : ℤ) - c.a₂ ∨
    i = c.a₂ + c.a₃ + 2) : c.lx i = 0 := by
  rw [lx_eq, pairLinkSq_eq_zero h, Real.sqrt_zero]

lemma ly_eq_zero {i : ℤ} (h : i = (c.a₄ : ℤ) - c.a₅ ∨ i = (c.a₅ : ℤ) - c.a₄ ∨
    i = c.a₄ + c.a₅ + 2) : c.ly i = 0 := by
  rw [ly_eq, pairLinkSq_eq_zero h, Real.sqrt_zero]

lemma lx_sq {i : ℤ} (h1 : (c.a₂ : ℤ) - c.a₃ ≤ i) (h2 : (c.a₃ : ℤ) - c.a₂ ≤ i)
    (h3 : i ≤ c.a₂ + c.a₃ + 2) : c.lx i ^ 2 = linkSq c.a c.m ((i : ℝ) / 2) := by
  rw [lx_eq, Real.sq_sqrt (pairLinkSq_nonneg h1 h2 h3), pairLinkSq_eq_linkSq]; rfl

lemma ly_sq {i : ℤ} (h1 : (c.a₄ : ℤ) - c.a₅ ≤ i) (h2 : (c.a₅ : ℤ) - c.a₄ ≤ i)
    (h3 : i ≤ c.a₄ + c.a₅ + 2) : c.ly i ^ 2 = linkSq c.b c.n ((i : ℝ) / 2) := by
  rw [ly_eq, Real.sq_sqrt (pairLinkSq_nonneg h1 h2 h3), pairLinkSq_eq_linkSq]; rfl

/-- On a retained site the weight (6) is the one with the squared links. -/
lemma WL_eq_W {p : ℤ × ℤ} (hp : p ∈ c.sites) (α β : ℝ → ℝ) : c.WL α β p = c.W α β p := by
  have h := sites_iff.1 hp
  unfold Spins.WL Spins.W
  rw [lx_sq (by omega) (by omega) (by omega), lx_sq (by omega) (by omega) (by omega),
    ly_sq (by omega) (by omega) (by omega), ly_sq (by omega) (by omega) (by omega),
    show (((p.1 + 2 : ℤ) : ℝ) / 2) = el p + 1 by unfold el; push_cast; ring,
    show (((p.2 + 2 : ℤ) : ℝ) / 2) = ek p + 1 by unfold ek; push_cast; ring]
  rfl

lemma support_finite {A : Finset (ℤ × ℤ)} {ψ : ℤ × ℤ → ℝ} (hψ : ∀ p ∉ A, ψ p = 0) :
    ψ.support.Finite :=
  A.finite_toSet.subset fun p hp => by
    by_contra h; exact hp (hψ p h)

/-- Inequality (7) from the sign of the exterior outputs. -/
lemma multiplier_of_exterior {α β : ℝ → ℝ} {I O : Finset (ℤ × ℤ)} (hI : I ⊆ c.sites)
    {ψ : ℤ × ℤ → ℝ} (hψ : ∀ p ∉ I, ψ p = 0) (hO : ∀ q ∉ O, c.Z ψ q * c.mulU' α β ψ q ≤ 0) :
    ∑ p ∈ I, c.W α β p * ψ p ^ 2 ≤ ∑ q ∈ O, c.Z ψ q * c.mulU' α β ψ q := by
  rw [sum_congr rfl fun p hp => by rw [← WL_eq_W (hI hp)]]
  exact (null_multiplier c α β (support_finite hψ)).sum_le hO fun q hq => by rw [hψ q hq]; ring

/-- The four neighbours: a term of `Z ψ` vanishes unless the neighbour is an input and the link is
interior to the rectangle. -/
lemma terms_zero {I : Finset (ℤ × ℤ)} {ψ : ℤ × ℤ → ℝ} (hψ : ∀ p ∉ I, ψ p = 0) (i j : ℤ) :
    ((i + 2, j) ∈ I ∧ i + 2 ≠ (c.a₂ : ℤ) - c.a₃ ∧ i + 2 ≠ (c.a₃ : ℤ) - c.a₂ ∨
        c.lx (i + 2) * ψ (i + 2, j) = 0) ∧
      ((i - 2, j) ∈ I ∧ i ≠ c.a₂ + c.a₃ + 2 ∨ c.lx i * ψ (i - 2, j) = 0) ∧
      ((i, j + 2) ∈ I ∧ j + 2 ≠ (c.a₄ : ℤ) - c.a₅ ∧ j + 2 ≠ (c.a₅ : ℤ) - c.a₄ ∨
        c.ly (j + 2) * ψ (i, j + 2) = 0) ∧
      ((i, j - 2) ∈ I ∧ j ≠ c.a₄ + c.a₅ + 2 ∨ c.ly j * ψ (i, j - 2) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : (i + 2, j) ∈ I
    · by_cases h' : i + 2 = (c.a₂ : ℤ) - c.a₃ ∨ i + 2 = (c.a₃ : ℤ) - c.a₂
      · right; rw [lx_eq_zero (by tauto), zero_mul]
      · left; tauto
    · right; rw [hψ _ h, mul_zero]
  · by_cases h : (i - 2, j) ∈ I
    · by_cases h' : i = c.a₂ + c.a₃ + 2
      · right; rw [lx_eq_zero (by tauto), zero_mul]
      · left; tauto
    · right; rw [hψ _ h, mul_zero]
  · by_cases h : (i, j + 2) ∈ I
    · by_cases h' : j + 2 = (c.a₄ : ℤ) - c.a₅ ∨ j + 2 = (c.a₅ : ℤ) - c.a₄
      · right; rw [ly_eq_zero (by tauto), zero_mul]
      · left; tauto
    · right; rw [hψ _ h, mul_zero]
  · by_cases h : (i, j - 2) ∈ I
    · by_cases h' : j = c.a₄ + c.a₅ + 2
      · right; rw [ly_eq_zero (by tauto), zero_mul]
      · left; tauto
    · right; rw [hψ _ h, mul_zero]

/-- Clears the four alternatives. -/
local macro "clean" : tactic =>
  `(tactic| clear $(Lean.mkIdent `tA) $(Lean.mkIdent `tB) $(Lean.mkIdent `tC) $(Lean.mkIdent `tD))

/-- Proves that a neighbour is no input when the output `hq` is exterior. -/
local macro "site" : tactic =>
  `(tactic| (
    intro h
    refine $(Lean.mkIdent `hq) ?_
    clear $(Lean.mkIdent `hq)
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega))

/-- The exterior outputs of the sources. -/
lemma exterior_src (h2 : Even (c.a₂ + c.a₃)) {α β : ℝ → ℝ} (hs : c.SrcSigns α β)
    {ψ : ℤ × ℤ → ℝ} (hψ : ∀ p ∉ c.src, ψ p = 0) :
    ∀ q ∉ c.tgt, c.Z ψ q * c.mulU' α β ψ q ≤ 0 := by
  rintro ⟨i, j⟩ hq
  obtain ⟨tA, tB, tC, tD⟩ := terms_zero (c := c) hψ i j
  obtain ⟨k, hk⟩ := h2
  rw [tgt_iff, sites_iff] at hq
  simp only [src_iff, sites_iff] at tA tB tC tD
  simp only [Spins.Z, linkOp, linkX_mk, linkY_mk, Spins.mulU']
  generalize c.lx (i + 2) * ψ (i + 2, j) = A at *
  generalize c.lx i * ψ (i - 2, j) = B at *
  generalize c.ly (j + 2) * ψ (i, j + 2) = C at *
  generalize c.ly j * ψ (i, j - 2) = D at *
  dsimp only at hq
  by_cases hw : Odd c.S ∧ i - j = c.S + 2 ∧ (c.S : ℤ) ≤ i + j
  · obtain ⟨ho, h3, h4⟩ := hw
    have hA : A = 0 := tA.resolve_left (by clear hq; clean; omega)
    have hD : D = 0 := tD.resolve_left (by clear hq; clean; omega)
    obtain ⟨hβ, hα⟩ := hs ho
    have h3' : (i : ℝ) - j = c.S + 2 := by exact_mod_cast h3
    have h4' : (c.S : ℝ) ≤ i + j := by exact_mod_cast h4
    have e1 : ed (i, j) = c.J + 1 := by unfold ed el ek Spins.J; linarith
    have e2 : 0 ≤ α (eu (i, j)) := hα _ (by unfold eu el ek Spins.J; linarith)
    rw [e1, hβ, hA, hD]
    nlinarith [mul_nonneg e2 (sq_nonneg (B + C))]
  · rw [Nat.odd_iff] at hw
    have hA : A = 0 := tA.resolve_left (by clean; site)
    have hB : B = 0 := tB.resolve_left (by clean; site)
    have hC : C = 0 := tC.resolve_left (by clean; site)
    have hD : D = 0 := tD.resolve_left (by clean; site)
    rw [hA, hB, hC, hD]; simp

/-- The exterior outputs of the inputs on `𝒫` with `d ≤ J - 1`. -/
lemma exterior_tgt (h2 : Even (c.a₂ + c.a₃)) {α β : ℝ → ℝ} (hs : c.TgtSigns α β)
    {ψ : ℤ × ℤ → ℝ} (hψ : ∀ p ∉ c.tgt.filter (fun p : ℤ × ℤ => p.1 - p.2 ≤ (c.S : ℤ) - 2), ψ p = 0) :
    ∀ q ∉ c.src, c.Z ψ q * c.mulU' α β ψ q ≤ 0 := by
  rintro ⟨i, j⟩ hq
  obtain ⟨tA, tB, tC, tD⟩ := terms_zero (c := c) hψ i j
  obtain ⟨k, hk⟩ := h2
  obtain ⟨hα0, hβ0, hα, hβ⟩ := hs
  rw [src_iff, sites_iff] at hq
  simp only [mem_filter, tgt_iff, sites_iff] at tA tB tC tD
  simp only [Spins.Z, linkOp, linkX_mk, linkY_mk, Spins.mulU']
  generalize c.lx (i + 2) * ψ (i + 2, j) = A at *
  generalize c.lx i * ψ (i - 2, j) = B at *
  generalize c.ly (j + 2) * ψ (i, j + 2) = C at *
  generalize c.ly j * ψ (i, j - 2) = D at *
  dsimp only at hq
  by_cases hw : i + j = c.S - 2 ∧ i - j ≤ c.S ∧ -(c.S : ℤ) - 2 ≤ i - j
  · obtain ⟨h3, h4, h5⟩ := hw
    have hB : B = 0 := tB.resolve_left (by clear hq; clean; omega)
    have hD : D = 0 := tD.resolve_left (by clear hq; clean; omega)
    have h3' : (i : ℝ) + j = c.S - 2 := by exact_mod_cast h3
    have h4' : (i : ℝ) - j ≤ c.S := by exact_mod_cast h4
    have h5' : -(c.S : ℝ) - 2 ≤ i - j := by exact_mod_cast h5
    have e1 : eu (i, j) = c.J - 1 := by unfold eu el ek Spins.J; linarith
    have e2 : β (ed (i, j)) ≤ 0 := hβ _ (by unfold ed el ek Spins.J; linarith)
      (by unfold ed el ek Spins.J; linarith)
    rw [e1, hα0, hB, hD]
    nlinarith [mul_nonneg (neg_nonneg.2 e2) (sq_nonneg (A + C))]
  by_cases hv : i - j = -(c.S : ℤ) - 2 ∧ (c.S : ℤ) - 2 ≤ i + j
  · obtain ⟨h3, h4⟩ := hv
    have hB : B = 0 := tB.resolve_left (by clear hq; clean; omega)
    have hC : C = 0 := tC.resolve_left (by clear hq; clean; omega)
    have h3' : (i : ℝ) - j = -(c.S : ℝ) - 2 := by exact_mod_cast h3
    have h4' : (c.S : ℝ) - 2 ≤ i + j := by exact_mod_cast h4
    have e1 : ed (i, j) = -c.J - 1 := by unfold ed el ek Spins.J; linarith
    have e2 : α (eu (i, j)) ≤ 0 := hα _ (by unfold eu el ek Spins.J; linarith)
    rw [e1, hβ0, hB, hC]
    nlinarith [mul_nonneg (neg_nonneg.2 e2) (sq_nonneg (A + D))]
  · have hA : A = 0 := tA.resolve_left (by clean; site)
    have hB : B = 0 := tB.resolve_left (by clean; site)
    have hC : C = 0 := tC.resolve_left (by clean; site)
    have hD : D = 0 := tD.resolve_left (by clean; site)
    rw [hA, hB, hC, hD]; simp

end UniformGap
