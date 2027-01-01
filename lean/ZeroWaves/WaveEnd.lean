/-
"Which Wave at Zero?" (`masses.tex`), Section 2: the series of the potential at the two ends in the variable `ξ = e^{-(y+it)}`, and its growth.
-/
import ZeroWaves.WaveDefs
import ZeroWaves.WaveSeries
import PhaseRule.LinearTestDom

namespace ZeroWaves.Ser

open Finset Complex PhaseRule.Connection PhaseRule ZeroWaves.Coeff ZeroWaves.Series PrescribedMean
open scoped ComplexConjugate

/-- The coefficients of the potential. -/
noncomputable def pr : End → ℕ → ℝ
  | .left m dn, j => j * ((4 * m ^ 2 - 1) + (-1) ^ j * (dn ^ 2 - 1)) / 4
  | .right lam, j => if j = 1 then lam / 16 else if j = 2 then 1 / 64 else 0

noncomputable def pa (E : End) (j : ℕ) : ℂ := (pr E j : ℂ)

theorem pa_zero (E : End) : pa E 0 = 0 := by cases E <;> simp [pa, pr]

theorem conj_pa (E : End) (j : ℕ) : conj (pa E j) = pa E j := conj_ofReal _

/-- The powers that bound the coefficients. -/
def Gd : End → ℝ → Prop
  | .left _ _, K => 1 < K
  | .right _, K => 0 < K

theorem Gd.pos {E : End} {K : ℝ} (h : Gd E K) : 0 < K := by
  cases E with
  | left m dn => exact one_pos.trans h
  | right lam => exact h

theorem pa_bound {E : End} {K : ℝ} (h : Gd E K) : ∃ M, 0 ≤ M ∧ ∀ j, ‖pa E j‖ ≤ M * K ^ j := by
  have hK := h.pos
  cases E with
  | left m dn =>
    have h : 1 < K := h
    have hx : ‖1 / K‖ < 1 := by rw [Real.norm_of_nonneg (by positivity), div_lt_one hK]; exact h
    have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hx)
    set T := ∑' j : ℕ, (j : ℝ) ^ 1 * (1 / K) ^ j with hT
    have hT0 : 0 ≤ T := tsum_nonneg fun _ => by positivity
    refine ⟨T * ((|4 * (m : ℝ) ^ 2 - 1| + |(dn : ℝ) ^ 2 - 1|) / 4), by positivity, fun j => ?_⟩
    have h1 : (j : ℝ) ≤ T * K ^ j := by
      have h2 : (j : ℝ) ^ 1 * (1 / K) ^ j ≤ T := hs.le_tsum j fun _ _ => by positivity
      rw [pow_one, div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at h2
      exact h2
    have h2 : |(4 * (m : ℝ) ^ 2 - 1) + (-1) ^ j * ((dn : ℝ) ^ 2 - 1)| ≤ |4 * (m : ℝ) ^ 2 - 1| + |(dn : ℝ) ^ 2 - 1| := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [pa, norm_real, Real.norm_eq_abs, pr, abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc _ ≤ T * K ^ j * (|4 * (m : ℝ) ^ 2 - 1| + |(dn : ℝ) ^ 2 - 1|) / 4 := by gcongr
      _ = _ := by ring
  | right lam =>
    refine ⟨|(lam : ℝ)| / 16 / K + 1 / 64 / K ^ 2, by positivity, fun j => ?_⟩
    rw [pa, norm_real, Real.norm_eq_abs, pr]
    split_ifs with h1 h2
    · subst h1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16), add_mul, pow_one, div_mul_cancel₀ _ hK.ne']
      have : 0 ≤ 1 / 64 / K ^ 2 * K := by positivity
      linarith
    · subst h2
      rw [abs_of_pos (by norm_num), add_mul, div_mul_cancel₀ _ (by positivity)]
      have : 0 ≤ |(lam : ℝ)| / 16 / K * K ^ 2 := by positivity
      linarith
    · rw [abs_zero]; positivity

/-- Every point of the end is inside the radius of convergence. -/
theorem exists_Gd {E : End} {y : ℝ} (hy : y ∈ E.rad) : ∃ K, Gd E K ∧ Real.exp (-y) * K < 1 := by
  cases E with
  | left m dn =>
    have hy : 0 < y := hy
    have h1 : Real.exp (-y) * Real.exp (y / 2) < 1 := by
      rw [← Real.exp_add]; exact Real.exp_lt_one_iff.2 (by linarith)
    exact ⟨Real.exp (y / 2), Real.one_lt_exp_iff.2 (by linarith), h1⟩
  | right lam =>
    refine ⟨Real.exp y / 2, by show 0 < _; positivity, ?_⟩
    rw [mul_div_assoc', ← Real.exp_add]; norm_num

theorem pa_conv {E : End} {K : ℝ} (h : Gd E K) : Conv (pa E) K⁻¹ := by
  obtain ⟨M, -, hb⟩ := pa_bound h
  exact conv_of_bound h.pos hb

theorem psum_conj {a : ℕ → ℂ} (ha : ∀ j, conj (a j) = a j) (ξ : ℂ) : psum a (conj ξ) = conj (psum a ξ) := by
  unfold psum
  rw [conj_tsum]
  exact tsum_congr fun j => by rw [map_mul, ha, map_pow]

theorem psum_right (lam : ℤ) (ξ : ℂ) : psum (pa (.right lam)) ξ = lam / 16 * ξ + ξ ^ 2 / 64 := by
  unfold psum
  rw [tsum_eq_sum (s := range 3) fun j hj => ?_]
  · simp [sum_range_succ, pa, pr]; ring
  · have : 3 ≤ j := by simpa using hj
    simp [pa, pr, show j ≠ 1 by omega, show j ≠ 2 by omega]

theorem hasSum_left (m dn : ℕ) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    psum (pa (.left m dn)) ξ = ((4 * m ^ 2 - 1) * (ξ / (1 - ξ) ^ 2) - (dn ^ 2 - 1) * (ξ / (1 + ξ) ^ 2)) / 4 := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hξ
  have h2 := hasSum_coe_mul_geometric_of_norm_lt_one (r := -ξ) (by rwa [norm_neg])
  refine (((h1.mul_left ((4 * m ^ 2 - 1 : ℂ))).add (h2.mul_left ((dn : ℂ) ^ 2 - 1))).div_const 4 |>.congr_fun fun j => ?_).tsum_eq.trans ?_
  · simp only [pa, pr]
    push_cast
    rw [neg_pow ξ]; ring
  · rw [sub_neg_eq_add]; ring

/-- At the left end this is the coefficient of the strip at `c = 0`. -/
theorem psum_left (m dn : ℕ) {w : ℂ} (hw : 0 < w.re) : psum (pa (.left m dn)) (exp (-w)) = coeff m (dn / 2 : ℝ) 0 0 w := by
  have h0 : ‖exp (-w)‖ < 1 := by rw [norm_exp, neg_re]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hne := exp_ne_zero (-w)
  have h1 : 1 - exp (-w) ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at h0; exact lt_irrefl _ h0
  have h2 : 1 + exp (-w) ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at h0; exact lt_irrefl _ h0
  have hcosh : cosh w = (exp (-w) + (exp (-w))⁻¹) / 2 := by rw [cosh, exp_neg, inv_inv]; ring
  rw [hasSum_left m dn h0, coeff, hcosh]
  generalize exp (-w) = q at *
  have e1 : (q + q⁻¹) / 2 - 1 = (1 - q) ^ 2 / (2 * q) := by field_simp; ring
  have e2 : (q + q⁻¹) / 2 + 1 = (1 + q) ^ 2 / (2 * q) := by field_simp; ring
  rw [e1, e2]
  push_cast
  field_simp
  ring

/-- The potential is the imaginary part of the series. -/
theorem pot_eq (E : End) {y : ℝ} (hy : y ∈ E.rad) (t : ℝ) : E.pot (y, t) = 4 * (psum (pa E) (exp (-(y + t * I)))).im := by
  cases E with
  | left m dn =>
    have hy : 0 < y := hy
    have h1 : 0 < (y + t * I : ℂ).re := by simpa using hy
    rw [psum_left m dn h1]
    have := LinearTest.potential_eq (m := m) (n := dn / 2) (lam := 0) (c := 0) (p := (y, t)) (Or.inl h1)
    simpa [End.pot, leftV] using this
  | right lam =>
    rw [psum_right]
    have h1 : exp (-(y + t * I)) = (Real.exp (-y) : ℂ) * (Real.cos t - Real.sin t * I) := by
      rw [neg_add, exp_add, ofReal_exp, ofReal_neg, show -(t * I : ℂ) = ((-t : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [h1]
    simp only [End.pot, rightV]
    generalize Real.exp (-y) = q
    generalize Real.cos t = c
    generalize Real.sin t = s
    rw [show (lam / 16 : ℂ) * ((q : ℂ) * (c - s * I)) + ((q : ℂ) * (c - s * I)) ^ 2 / 64 =
      ((lam / 16 * q * c + q ^ 2 * (c ^ 2 - s ^ 2) / 64 : ℝ) : ℂ) + ((-(lam / 16 * q * s) - q ^ 2 * (2 * c * s) / 64 : ℝ) : ℂ) * I by
        push_cast; linear_combination ((q : ℂ) ^ 2 * (s : ℂ) ^ 2 / 64) * I_sq]
    simp only [add_im, ofReal_im, im_ofReal_mul, I_im, zero_add]
    ring

end ZeroWaves.Ser
