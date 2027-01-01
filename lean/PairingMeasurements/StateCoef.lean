/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the coordinates of a wave on the grid in the basis of a sector (`coef_match`, `coef_other`).
-/
import PairingMeasurements.StateColG
import PairingMeasurements.StateShift
import ConservedQuantity.MiddlePair

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings.Wave PairingMeasurements.State Form SectorRow Radial
open ConservedQuantity.Middle (nu)

variable {a : Fin 5 → ℕ} {y : ℕ} {D : Dat} {e : ℕ → SpinIndex a → ℂ}

/-- The factor of a wave. -/
noncomputable def wf (p N : ℝ) : ℂ := ((√N)⁻¹ : ℝ) * Middle.ph p (Real.log N)

lemma wf_norm (p N : ℝ) : ‖wf p N‖ = (√N)⁻¹ := by
  unfold wf
  rw [norm_mul, Middle.norm_ph, mul_one, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]

lemma log_near {x x' x₀ : ℝ} (h0 : 0 < x₀) (hx : x₀ ≤ x) (hx' : x₀ ≤ x') : |Real.log x - Real.log x'| ≤ |x - x'| / x₀ := by
  have key : ∀ x x' : ℝ, x₀ ≤ x → x₀ ≤ x' → Real.log x - Real.log x' ≤ |x - x'| / x₀ := fun x x' hx hx' => by
    have p1 : 0 < x := h0.trans_le hx
    have p2 : 0 < x' := h0.trans_le hx'
    rw [← Real.log_div p1.ne' p2.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [show x / x' - 1 = (x - x') / x' by field_simp]
    exact (div_le_div_of_nonneg_right (le_abs_self _) p2.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) h0 hx')
  rw [abs_le]
  have h1 := key x x' hx hx'
  have h2 := key x' x hx' hx
  rw [abs_sub_comm x' x] at h2
  constructor <;> linarith

lemma wf_near {p x x' x₀ : ℝ} (hp : |p| ≤ 1) (h0 : 0 < x₀) (hx : x₀ ≤ x) (hx' : x₀ ≤ x') : ‖wf p x - wf p x'‖ ≤ 2 * |x - x'| / (x₀ * √x₀) := by
  have p1 : 0 < x := h0.trans_le hx
  have p2 : 0 < x' := h0.trans_le hx'
  have s0 : 0 < √x₀ := Real.sqrt_pos.2 h0
  have s1 : √x₀ ≤ √x := Real.sqrt_le_sqrt hx
  have s2 : √x₀ ≤ √x' := Real.sqrt_le_sqrt hx'
  have t0 := Real.sq_sqrt h0.le
  have t1 := Real.sq_sqrt p1.le
  have t2 := Real.sq_sqrt p2.le
  have e1 : wf p x - wf p x' = (((√x)⁻¹ - (√x')⁻¹ : ℝ) : ℂ) * Middle.ph p (Real.log x) + ((√x')⁻¹ : ℝ) * (Middle.ph p (Real.log x) - Middle.ph p (Real.log x')) := by unfold wf; push_cast; ring
  have b1 : |(√x)⁻¹ - (√x')⁻¹| ≤ |x - x'| / (x₀ * √x₀) := by
    have q1 : 0 < √x := s0.trans_le s1
    have q2 : 0 < √x' := s0.trans_le s2
    have e2 : (√x)⁻¹ - (√x')⁻¹ = (x' - x) / (√x * √x' * (√x + √x')) := by
      rw [← t1, ← t2]; field_simp; rw [Real.sqrt_sq q1.le, Real.sqrt_sq q2.le]; ring
    rw [e2, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < √x * √x' * (√x + √x'))]
    refine div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ?_
    calc x₀ * √x₀ = √x₀ * √x₀ * √x₀ := by rw [← sq, t0]
      _ ≤ √x * √x' * (√x + √x') := mul_le_mul (mul_le_mul s1 s2 s0.le q1.le) (by linarith) s0.le (by positivity)
  have b2 : ‖Middle.ph p (Real.log x) - Middle.ph p (Real.log x')‖ ≤ |x - x'| / x₀ := by
    have h3 := exp_I_sub (-(p * Real.log x)) (-(p * Real.log x'))
    have e3 : ∀ z, Middle.ph p z = Complex.exp (Complex.I * ((-(p * z) : ℝ) : ℂ)) := fun z => by unfold Middle.ph; congr 1; push_cast; ring
    rw [e3, e3]
    refine h3.trans ?_
    rw [show -(p * Real.log x) - -(p * Real.log x') = -(p * (Real.log x - Real.log x')) by ring, abs_neg, abs_mul]
    calc _ ≤ 1 * (|x - x'| / x₀) := mul_le_mul hp (log_near h0 hx hx') (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Middle.norm_ph, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  have b3 : (√x')⁻¹ * ‖Middle.ph p (Real.log x) - Middle.ph p (Real.log x')‖ ≤ (√x₀)⁻¹ * (|x - x'| / x₀) := mul_le_mul (inv_anti₀ s0 s2) b2 (norm_nonneg _) (inv_pos.2 s0).le
  have e4 : (√x₀)⁻¹ * (|x - x'| / x₀) = |x - x'| / (x₀ * √x₀) := by field_simp
  rw [e4] at b3
  rw [mul_div_assoc, two_mul]; exact add_le_add b1 b3

section Row

variable {U : EuclideanSpace ℂ (Gs a) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex a)} {Y : Op a}

/-- The row of a basis vector. -/
lemma exists_row (hU : IsIso a U) (h : Frame a y (pairCas a 1 2) Y D e) {i : ℕ} (hi : i < D.n) : ∃ x : ℤ, (x : ℝ) = 2 * D.ell i ∧ (x - a 1 - a 2) % 2 = 0 ∧ x ≤ a 1 + a 2 := by
  have h1 := secSp_inv (eb_mem h hi)
  rw [← hU.range] at h1
  obtain ⟨v, hv⟩ := h1
  replace hv : U v = eb e i := hv
  have h0 : v ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hv
    have h4 := h.orth i hi i hi
    have h5 : e i = 0 := (congrArg WithLp.ofLp hv).symm
    rw [h5, ite_eq_left rfl] at h4; simp at h4
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra hc; push Not at hc; exact h0 (by ext p; exact hc p)
  have h2 := row_support hU (D.ell_nonneg i) (by rw [hv]; exact congrArg (WithLp.toLp 2) (h.diag i hi)) hp
  exact ⟨p.1.1, h2, (mem_gridSite.1 p.2).1.2.2.2, (mem_gridSite.1 p.2).1.2.2.1⟩

/-- A coordinate sees one row only. -/
lemma co_row (hU : IsIso a U) (h : Frame a y (pairCas a 1 2) Y D e) {i : ℕ} (hi : i < D.n) {x : ℤ} (hx : (x : ℝ) = 2 * D.ell i) (v : EuclideanSpace ℂ (Gs a)) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ p : Gs a, p.1.1 = x → ‖v p‖ ≤ B) : ‖co e (U v) i‖ ≤ (2 * a 0 + 1) * B := by
  have h1 := secSp_inv (eb_mem h hi)
  rw [← hU.range] at h1
  obtain ⟨z, hz⟩ := h1
  replace hz : U z = eb e i := hz
  have hs : ∀ p : Gs a, z p ≠ 0 → p.1.1 = x := fun p hp => by
    have h2 := row_support hU (D.ell_nonneg i) (by rw [hz]; exact congrArg (WithLp.toLp 2) (h.diag i hi)) hp
    exact_mod_cast h2.trans hx.symm
  let v' : EuclideanSpace ℂ (Gs a) := WithLp.toLp 2 fun p => if p.1.1 = x then v p else 0
  have h3 : co e (U v) i = inner ℂ z v' := by
    rw [co_inner, ← hz, U.inner_map_map, inner_grid, inner_grid]
    refine sum_congr rfl fun p _ => ?_
    change _ = star (z p) * (if p.1.1 = x then v p else 0)
    by_cases h4 : z p = 0
    · rw [h4, star_zero, zero_mul, zero_mul]
    · rw [ite_eq_left (hs p h4)]
  have h5 : ‖z‖ = 1 := by
    rw [← U.norm_map, hz]
    have h4 : (inner ℂ (eb e i) (eb e i) : ℂ) = 1 := by rw [← co_inner]; exact (h.orth i hi i hi).trans (ite_eq_left rfl)
    rw [inner_self_eq_norm_sq_to_K] at h4
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (Complex.ofReal_injective (by push_cast; exact h4))
  rw [h3]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [h5, one_mul]
  refine row_norm a x v' hB (fun p hp => ite_eq_right hp) fun p hp => ?_
  rw [show v' p = v p from ite_eq_left hp]; exact hv p hp

end Row

end PairingMeasurements.StateSite
