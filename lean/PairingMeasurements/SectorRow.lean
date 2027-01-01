/-
The Casimir of the second pair in the basis of the first pair, in one sector: a real tridiagonal matrix after a change of the phases.
-/
import PairingMeasurements.SectorDat

namespace PairingMeasurements.SectorRow

open Matrix Finset VolumeGap Radial SectorDat

variable {c b₁ b₂ b₃ b₄ y : ℕ}

/-- The matrix of the second Casimir on the sites. -/
noncomputable def big (c b₁ b₂ b₃ b₄ : ℕ) (m : Matrix (gridSite c b₁ b₂ b₃ b₄) (gridSite c b₁ b₂ b₃ b₄) ℂ) : Matrix (gridSite c b₁ b₂ b₃ b₄) (gridSite c b₁ b₂ b₃ b₄) ℂ :=
  (cas c + cas b₁) • 1 - gK c b₁ b₂ b₃ b₄ - gG c b₁ b₂ b₃ b₄ + m

/-- The real tridiagonal matrix. -/
noncomputable def tri (D : Dat) (i j : ℕ) : ℝ :=
  if i = j then D.vd (D.ell i) else if j = i + 1 then -√(D.cb (D.ell i) * D.ca (D.ell j)) else if i = j + 1 then -√(D.cb (D.ell j) * D.ca (D.ell i)) else 0

variable {m : Matrix (gridSite c b₁ b₂ b₃ b₄) (gridSite c b₁ b₂ b₃ b₄) ℂ}

lemma casZ_real (x : ℤ) : casZ x = ((rcas x : ℝ) : ℂ) := by unfold casZ rcas; push_cast; ring

lemma diag_entry (hm : LinkRel (cas b₁) (cas b₂) (gK c b₁ b₂ b₃ b₄) (gL c b₁ b₂ b₃ b₄) (gG c b₁ b₂ b₃ b₄) m) (p : gridSite c b₁ b₂ b₃ b₄) :
    m p p = (((rcas b₁ - rcas b₂) * ((rcas c - rcas p.1.1 - rcas p.1.2) / 2) / rcas p.1.1 : ℝ) : ℂ) := by
  have hc : ∀ n : ℕ, cas n = ((rcas n : ℝ) : ℂ) := fun n => by unfold cas rcas; push_cast; ring
  have h0 := (site_nonneg p).1
  rcases h0.eq_or_lt with h0 | h0
  swap
  · have h1 : 0 < rcas p.1.1 := by
      have : (0 : ℝ) < p.1.1 := by exact_mod_cast h0
      unfold rcas; positivity
    have h2 := congrFun (congrFun hm.double p) p
    simp only [gK, gG, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, diagonal_apply_eq, smul_eq_mul, casZ_real, hc] at h2
    have h3 : ((rcas p.1.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    push_cast
    field_simp
    linear_combination (-1 / 2 : ℂ) * h2
  have h1 : rcas p.1.1 = 0 := by rw [← h0]; unfold rcas; simp
  rw [h1, div_zero, Complex.ofReal_zero]
  have hg := mem_gridSite.1 p.2
  have hb : b₁ = b₂ := by omega
  have hy : p.1.2 = c := by omega
  have hh : ∀ q, m p q * m q p = ((‖m p q‖ ^ 2 : ℝ) : ℂ) := fun q => by
    have : star (m p q) = m q p := congrFun (congrFun hm.herm q) p
    rw [← this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have l1 : (m * (gK c b₁ b₂ b₃ b₄ * m - m * gK c b₁ b₂ b₃ b₄)) p p = ((∑ q, rcas q.1.1 * ‖m p q‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]; push_cast
    refine sum_congr rfl fun q _ => ?_
    have := hh q
    push_cast at this
    rw [Matrix.sub_apply, gK, diagonal_mul, mul_diagonal, casZ_real, casZ_real, h1, ← this]; push_cast; ring
  have l2 : ((gK c b₁ b₂ b₃ b₄ * m - m * gK c b₁ b₂ b₃ b₄) * m) p p = -((∑ q, rcas q.1.1 * ‖m p q‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]; push_cast
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun q _ => ?_
    have := hh q
    push_cast at this
    rw [Matrix.sub_apply, gK, diagonal_mul, mul_diagonal, casZ_real, casZ_real, h1, ← this]; push_cast; ring
  have l3 : (m * m) p p = ((∑ q, ‖m p q‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]; push_cast
    exact sum_congr rfl fun q _ => by rw [hh]; push_cast; rfl
  have l4 : gG c b₁ b₂ b₃ b₄ p p = 0 := by
    rw [gG, diagonal_apply_eq, casZ_real, casZ_real, h1, hy, hc]; push_cast; ring
  have l5 : gL c b₁ b₂ b₃ b₄ p p = ((rcas c : ℝ) : ℂ) := by rw [gL, diagonal_apply_eq, casZ_real, hy]; push_cast; rfl
  have l6 : gK c b₁ b₂ b₃ b₄ p p = 0 := by rw [gK, diagonal_apply_eq, casZ_real, h1, Complex.ofReal_zero]
  have l7 : (gG c b₁ b₂ b₃ b₄ * gG c b₁ b₂ b₃ b₄) p p = 0 := by
    have : (gG c b₁ b₂ b₃ b₄ * gG c b₁ b₂ b₃ b₄) p p = gG c b₁ b₂ b₃ b₄ p p * gG c b₁ b₂ b₃ b₄ p p := by simp [gG]
    rw [this, l4, zero_mul]
  have l8 : (gG c b₁ b₂ b₃ b₄ * gK c b₁ b₂ b₃ b₄) p p = 0 := by
    have : (gG c b₁ b₂ b₃ b₄ * gK c b₁ b₂ b₃ b₄) p p = gG c b₁ b₂ b₃ b₄ p p * gK c b₁ b₂ b₃ b₄ p p := by simp [gG, gK]
    rw [this, l4, zero_mul]
  have l9 : (gL c b₁ b₂ b₃ b₄ * gK c b₁ b₂ b₃ b₄) p p = 0 := by
    have : (gL c b₁ b₂ b₃ b₄ * gK c b₁ b₂ b₃ b₄) p p = gL c b₁ b₂ b₃ b₄ p p * gK c b₁ b₂ b₃ b₄ p p := by simp [gL, gK]
    rw [this, l6, mul_zero]
  have h2 := congrFun (congrFun hm.link p) p
  simp only [Matrix.sub_apply _ _ p p, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, l1, l2, l3, l4, l5, l7, l8, l9, hc, hb, smul_eq_mul, sub_self] at h2
  have h3 : 3 * ∑ q, rcas q.1.1 * ‖m p q‖ ^ 2 = -2 * ‖m p p‖ ^ 2 + 8 * rcas b₂ * rcas c := by
    have h4 : ∑ q, (2 * ‖m p q‖ ^ 2 - rcas q.1.1 * ‖m p q‖ ^ 2) = 2 * ‖m p p‖ ^ 2 := by
      rw [sum_eq_single p (fun q _ hq => ?_) fun h => absurd (mem_univ p) h, h1]; · ring
      by_cases h5 : m p q = 0
      · simp [h5]
      · have h6 := link_support hm h5
        have h7 : q.1.1 = 2 := by
          have h8 := (site_nonneg q).1
          rcases h6.2 with h | h | h
          · exact absurd (Subtype.ext (Prod.ext h.symm h6.1.symm)) hq
          · omega
          · omega
        rw [h7]; unfold rcas; push_cast; ring
    rw [sum_sub_distrib, ← mul_sum] at h4
    have h5 : (2 * ∑ q, rcas q.1.1 * ‖m p q‖ ^ 2 : ℝ) = -(2 * ∑ q, ‖m p q‖ ^ 2) + 8 * rcas b₂ * rcas c := by
      have h6 : ((2 * ∑ q, rcas q.1.1 * ‖m p q‖ ^ 2 : ℝ) : ℂ) = ((-(2 * ∑ q, ‖m p q‖ ^ 2) + 8 * rcas b₂ * rcas c : ℝ) : ℂ) := by
        push_cast at h2 ⊢
        linear_combination h2
      exact_mod_cast h6
    linarith
  have h4 : 3 * ∑ q, rcas q.1.1 * ‖m p q‖ ^ 2 = 8 * rcas b₂ * rcas c := by
    by_cases h5 : ((2 : ℤ), (c : ℤ)) ∈ gridSite c b₁ b₂ b₃ b₄
    · rw [sum_eq_single ⟨_, h5⟩ (fun q _ hq => ?_) fun h => absurd (mem_univ _) h]
      · have h6 := link_modulus hm (p := p) (q := ⟨_, h5⟩) (by dsimp only; omega) hy.symm
        have h7 := congrArg (· ^ 2) h6
        dsimp only at h7 ⊢
        have hf := gridX_factors_nonneg (S := c) (a₂ := b₁) (a₃ := b₂) (p := ((2 : ℤ), (c : ℤ))) (by
          have := mem_gridSite.1 h5; dsimp only at *; omega) (by
          have := mem_gridSite.1 h5; dsimp only at *; omega) (by
          have := mem_gridSite.1 h5; dsimp only at *; omega) (by
          have := mem_gridSite.1 h5; dsimp only at *; omega) (by
          have := mem_gridSite.1 h5; dsimp only at *; omega) (by
          have := mem_gridSite.1 h5; dsimp only at *; omega)
        dsimp only at hf
        unfold gridX at h7
        dsimp only at h7
        rw [norm_mul, mul_pow, mul_pow, Real.sq_sqrt hf.1, Real.sq_sqrt (mul_nonneg hf.2.1 hf.2.2)] at h7
        have h8 : ‖(((2 : ℤ) : ℂ))‖ ^ 2 = 4 := by norm_num
        rw [h8] at h7
        have h9 : ‖m p ⟨(2, (c : ℤ)), h5⟩‖ ^ 2 = 4 / 3 * rcas b₂ * rcas c := by
          rw [← mul_right_inj' (four_ne_zero (α := ℝ)), h7, hb]
          unfold pairLinkSq gridF gridG rcas; push_cast; ring
        rw [h9]; unfold rcas; push_cast; ring
      · by_cases h6 : m p q = 0
        · simp [h6]
        · have h7 := link_support hm h6
          rcases h7.2 with h | h | h
          · rw [← h, h1, zero_mul]
          · have := (site_nonneg q).1; omega
          · exact absurd (Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))) hq
    · have h6 : b₂ = 0 ∨ c = 0 := by
        by_contra h7
        push Not at h7
        refine h5 (mem_gridSite.2 ?_)
        dsimp only
        omega
      have h7 : rcas b₂ * rcas c = 0 := by rcases h6 with h | h <;> rw [h] <;> unfold rcas <;> simp
      rw [mul_assoc, h7, mul_zero, sum_eq_zero fun q _ => ?_, mul_zero]
      by_cases h6 : m p q = 0
      · simp [h6]
      · have h7 := link_support hm h6
        rcases h7.2 with h | h | h
        · rw [← h, h1, zero_mul]
        · have := (site_nonneg q).1; omega
        · exact absurd (by rw [show ((2 : ℤ), (c : ℤ)) = q.1 from Prod.ext (by dsimp only; omega) (by dsimp only; omega)]; exact q.2) h5
  rw [h4] at h3
  have : ‖m p p‖ ^ 2 = 0 := by linarith
  simpa using this

end PairingMeasurements.SectorRow
