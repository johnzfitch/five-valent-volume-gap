/-
Differences of the logarithmic mean of the symbols `1 - (ζ/(δ+ζ))³`: a crude Lipschitz bound, and two bounds that depend only on the
ratio of the distances to the critical frequencies.
-/
import HalfStrip.FreeTailMulFlat

namespace HalfStrip.FreeTail.Mul

open MeasureTheory Set

theorem add_ne {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 ≤ z.re) : (δ : ℂ) + z ≠ 0 :=
  norm_pos_iff.1 (hδ.trans_le (le_norm_add hδ.le hz))

theorem mean_integrable {L : ℝ} (hL : 0 < L) (w ξ : ℝ) :
    IntervalIntegrable (fun δ : ℝ => (1 - flat δ w ξ) / δ) volume (Real.exp (-L)) 1 := by
  have h1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ContinuousOn.intervalIntegrable fun δ hδ => ContinuousAt.continuousWithinAt ?_
  rw [uIcc_of_le h1] at hδ
  have h0 : 0 < δ := (Real.exp_pos _).trans_le hδ.1
  have := add_ne h0 (zeta_re (w := w) ξ)
  have : (δ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  unfold flat
  fun_prop (disch := assumption)

/-- A bound for the integrand gives a bound for the difference of the means. -/
theorem mean_sub_le {L : ℝ} (hL : 0 < L) (w ξ η : ℝ) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (Real.exp (-L)) 1)
    (h : ∀ δ, Real.exp (-L) ≤ δ → δ ≤ 1 → ‖flat δ w ξ - flat δ w η‖ ≤ δ * f δ) :
    L * ‖meanSym L w ξ - meanSym L w η‖ ≤ ∫ δ in Real.exp (-L)..1, f δ := by
  have h1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e : meanSym L w ξ - meanSym L w η = (1 / L : ℝ) * ∫ δ in Real.exp (-L)..1, (flat δ w η - flat δ w ξ) / δ := by
    unfold meanSym
    rw [← mul_sub, ← intervalIntegral.integral_sub (mean_integrable hL w ξ) (mean_integrable hL w η)]
    congr 2; ext δ; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_one_div_cancel hL.ne', one_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le h1 (Filter.Eventually.of_forall fun δ hδ => ?_) hf
  have h0 : 0 < δ := (Real.exp_pos _).trans hδ.1
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_le_iff₀ h0, norm_sub_rev, mul_comm]
  exact h δ hδ.1.le hδ.2

theorem integral_inv_exp {L : ℝ} : ∫ δ in Real.exp (-L)..1, δ⁻¹ = L := by
  rw [integral_inv_of_pos (Real.exp_pos _) one_pos, one_div, Real.log_inv, Real.log_exp, neg_neg]

theorem inv_integrable {L : ℝ} (hL : 0 < L) : IntervalIntegrable (fun δ : ℝ => δ⁻¹) volume (Real.exp (-L)) 1 := by
  refine intervalIntegral.intervalIntegrable_inv (fun δ hδ => ?_) continuousOn_id
  rw [uIcc_of_le (Real.exp_le_one_iff.2 (by linarith))] at hδ
  exact ((Real.exp_pos _).trans_le hδ.1).ne'

theorem mean_norm {L : ℝ} (hL : 0 < L) (w ξ : ℝ) : ‖meanSym L w ξ‖ ≤ 2 := by
  have h1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold meanSym
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have : ‖∫ δ in Real.exp (-L)..1, (1 - flat δ w ξ) / δ‖ ≤ ∫ δ in Real.exp (-L)..1, 2 * δ⁻¹ := by
    refine intervalIntegral.norm_integral_le_of_norm_le h1 (Filter.Eventually.of_forall fun δ hδ => ?_) ((inv_integrable hL).const_mul 2)
    have h0 : 0 < δ := (Real.exp_pos _).trans hδ.1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_eq_mul_inv]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    have := flat_norm h0 w ξ
    simp only [norm_one]; linarith
  rw [intervalIntegral.integral_const_mul, integral_inv_exp] at this
  calc _ ≤ 1 / L * (2 * L) := by gcongr
    _ = 2 := by field_simp

theorem mean_lip {L w : ℝ} (hL : 0 < L) (hw : 0 ≤ w) (ξ η : ℝ) :
    ‖meanSym L w ξ - meanSym L w η‖ ≤ 24 * Real.pi * (1 + w) * Real.exp (2 * L) * |ξ - η| := by
  have h := mean_sub_le hL w ξ η (f := fun δ => 24 * Real.pi * (1 + w) * Real.exp (2 * L) * |ξ - η| * δ⁻¹) ((inv_integrable hL).const_mul _) ?_
  · rw [intervalIntegral.integral_const_mul, integral_inv_exp, mul_comm _ L] at h
    exact le_of_mul_le_mul_left h hL
  · intro δ h1 h2
    have h0 : 0 < δ := (Real.exp_pos _).trans_le h1
    refine (flat_lip hw h0 ξ η).trans ?_
    have e : δ * (24 * Real.pi * (1 + w) * Real.exp (2 * L) * |ξ - η| * δ⁻¹) = 24 * Real.pi * (1 + w) * Real.exp (2 * L) * |ξ - η| := by field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h3 : 1 ≤ Real.exp (2 * L) * δ ^ 2 := by
      calc 1 = Real.exp (2 * L) * Real.exp (-L) ^ 2 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
        _ ≤ _ := by gcongr
    rw [div_le_iff₀ (by positivity)]
    calc 24 * Real.pi * (δ + w) ≤ 24 * Real.pi * (1 + w) * 1 := by rw [mul_one]; gcongr
      _ ≤ 24 * Real.pi * (1 + w) * (Real.exp (2 * L) * δ ^ 2) := by gcongr
      _ = _ := by ring

/-- The difference of the symbols at one `δ`. -/
theorem flat_sub {δ : ℝ} (hδ : 0 < δ) (w ξ η : ℝ) :
    ‖flat δ w ξ - flat δ w η‖ ≤ δ * (6 * ‖zeta w ξ - zeta w η‖ / ((δ + ‖zeta w ξ‖) * (δ + ‖zeta w η‖))) := by
  have hz := zeta_re (w := w) ξ
  have hz' := zeta_re (w := w) η
  have c := cube_sub (norm_quot_le_one hδ hz) (norm_quot_le_one hδ hz') (norm_quot_le_one hδ hz) (norm_quot_le_one hδ hz')
  rw [quot_sub hδ hz hz'] at c
  have l1 := le_norm_add hδ.le hz
  have l2 := le_norm_add hδ.le hz'
  have k1 := norm_add_sq hδ.le hz
  have k2 := norm_add_sq hδ.le hz'
  refine c.trans ?_
  have a0 := norm_nonneg (zeta w ξ)
  have b0 := norm_nonneg (zeta w η)
  set N := ‖(δ : ℂ) + zeta w ξ‖
  set N' := ‖(δ : ℂ) + zeta w η‖
  have hN : 0 < N := hδ.trans_le l1
  have hN' : 0 < N' := hδ.trans_le l2
  have key : (δ + ‖zeta w ξ‖) * (δ + ‖zeta w η‖) ≤ 2 * (N * N') := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have r1 : (δ + ‖zeta w ξ‖) ^ 2 ≤ 2 * N ^ 2 := by nlinarith [sq_nonneg (δ - ‖zeta w ξ‖)]
    have r2 : (δ + ‖zeta w η‖) ^ 2 ≤ 2 * N' ^ 2 := by nlinarith [sq_nonneg (δ - ‖zeta w η‖)]
    calc _ = (δ + ‖zeta w ξ‖) ^ 2 * (δ + ‖zeta w η‖) ^ 2 := by ring
      _ ≤ (2 * N ^ 2) * (2 * N' ^ 2) := by gcongr
      _ = _ := by ring
  rw [mul_one, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 3 * (δ * ‖zeta w ξ - zeta w η‖))
  linarith

/-- The bound for close points: both values of `|ζ|` are at least `m`. -/
theorem mean_near {L w m : ℝ} (hL : 0 < L) (hm : 0 < m) {ξ η : ℝ} (h1 : m ≤ ‖zeta w ξ‖) (h2 : m ≤ ‖zeta w η‖) :
    L * ‖meanSym L w ξ - meanSym L w η‖ ≤ 6 * ‖zeta w ξ - zeta w η‖ / m := by
  have hexp := Real.exp_pos (-L)
  have hle : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hd : ∀ δ ∈ uIcc (Real.exp (-L)) 1, HasDerivAt (fun δ => -(6 * ‖zeta w ξ - zeta w η‖) * (δ + m)⁻¹)
      (6 * ‖zeta w ξ - zeta w η‖ / (δ + m) ^ 2) δ := fun δ hδ => by
    rw [uIcc_of_le hle] at hδ
    have h0 : δ + m ≠ 0 := by have := hexp.trans_le hδ.1; positivity
    convert! (((hasDerivAt_id δ).add_const m).inv h0).const_mul (-(6 * ‖zeta w ξ - zeta w η‖)) using 1
    simp only [id]; ring
  have hc : IntervalIntegrable (fun δ => 6 * ‖zeta w ξ - zeta w η‖ / (δ + m) ^ 2) volume (Real.exp (-L)) 1 := by
    refine ContinuousOn.intervalIntegrable fun δ hδ => ContinuousAt.continuousWithinAt ?_
    rw [uIcc_of_le hle] at hδ
    have h0 : (δ + m) ^ 2 ≠ 0 := by have := hexp.trans_le hδ.1; positivity
    fun_prop (disch := assumption)
  refine (mean_sub_le hL w ξ η hc fun δ hδ _ => ?_).trans ?_
  · have h0 : 0 < δ := hexp.trans_le hδ
    refine (flat_sub h0 w ξ η).trans ?_
    rw [sq]; gcongr
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc]
    have i1 : (Real.exp (-L) + m)⁻¹ ≤ m⁻¹ := inv_anti₀ hm (by linarith)
    have i2 : 0 ≤ (1 + m)⁻¹ := by positivity
    have i3 : 0 ≤ 6 * ‖zeta w ξ - zeta w η‖ := by positivity
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left i1 i3, mul_nonneg i3 i2]

theorem log_le_root {y : ℝ} (hy : 0 < y) : Real.log y ≤ 4 * √√y := by
  have h := Real.log_le_self (Real.sqrt_nonneg √y)
  rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hy.le] at h
  linarith

theorem mean_far_aux {L w : ℝ} (hL : 0 < L) {ξ η : ℝ} (h1 : 0 < ‖zeta w ξ‖) (h2 : ‖zeta w ξ‖ ≤ ‖zeta w η‖) :
    L * ‖meanSym L w ξ - meanSym L w η‖ ≤ 96 * √√(2 * (‖zeta w η‖ / ‖zeta w ξ‖)) := by
  have hexp := Real.exp_pos (-L)
  have hle : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hD : ‖zeta w ξ - zeta w η‖ ≤ 2 * ‖zeta w η‖ := (norm_sub_le _ _).trans (by linarith)
  set m := ‖zeta w ξ‖ with hm
  set M := ‖zeta w η‖ with hM
  have hM0 : 0 < M := h1.trans_le h2
  have hd : ∀ δ ∈ uIcc (Real.exp (-L)) 1, HasDerivAt (fun δ => 24 * (Real.log (δ + m) - Real.log (δ + 2 * M)))
      (24 * (1 / (δ + m) - 1 / (δ + 2 * M))) δ := fun δ hδ => by
    rw [uIcc_of_le hle] at hδ
    have h0 := hexp.trans_le hδ.1
    exact ((((hasDerivAt_id δ).add_const m).log (by simp only [id]; positivity)).sub
      (((hasDerivAt_id δ).add_const (2 * M)).log (by simp only [id]; positivity))).const_mul 24
  have hc : IntervalIntegrable (fun δ => 24 * (1 / (δ + m) - 1 / (δ + 2 * M))) volume (Real.exp (-L)) 1 := by
    refine ContinuousOn.intervalIntegrable fun δ hδ => ContinuousAt.continuousWithinAt ?_
    rw [uIcc_of_le hle] at hδ
    have h0 := hexp.trans_le hδ.1
    have h3 : δ + m ≠ 0 := by positivity
    have h4 : δ + 2 * M ≠ 0 := by positivity
    fun_prop (disch := assumption)
  refine (mean_sub_le hL w ξ η hc fun δ hδ _ => ?_).trans ?_
  · have h0 : 0 < δ := hexp.trans_le hδ
    refine (flat_sub h0 w ξ η).trans ?_
    rw [← hm, ← hM]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    calc _ ≤ 6 * (2 * M) / ((δ + m) * (δ + M)) := by gcongr
      _ ≤ _ := by
        rw [div_sub_div _ _ (by positivity) (by positivity), mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have : 6 * (2 * M) * (δ + 2 * M) ≤ 24 * (2 * M - m) * (δ + M) := by nlinarith [mul_nonneg h0.le (sub_nonneg.2 h2), mul_nonneg hM0.le (sub_nonneg.2 h2)]
        have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ δ + m)
        linarith
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc]
    have l1 : Real.log (1 + m) ≤ Real.log (1 + 2 * M) := Real.log_le_log (by positivity) (by linarith)
    have l2 : Real.log (Real.exp (-L) + 2 * M) - Real.log (Real.exp (-L) + m) ≤ Real.log (2 * (M / m)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) h1]
      nlinarith
    have := log_le_root (y := 2 * (M / m)) (by positivity)
    linarith

/-- The bound for distant points. -/
theorem mean_far {L w : ℝ} (hL : 0 < L) {ξ η : ℝ} (h1 : 0 < ‖zeta w ξ‖) (h2 : 0 < ‖zeta w η‖) :
    L * ‖meanSym L w ξ - meanSym L w η‖ ≤ 96 * √√(2 * (‖zeta w η‖ / ‖zeta w ξ‖ + ‖zeta w ξ‖ / ‖zeta w η‖)) := by
  rcases le_total ‖zeta w ξ‖ ‖zeta w η‖ with h | h
  · refine (mean_far_aux hL h1 h).trans ?_
    gcongr; linarith [show 0 ≤ ‖zeta w ξ‖ / ‖zeta w η‖ by positivity]
  · rw [norm_sub_rev]
    refine (mean_far_aux hL h2 h).trans ?_
    gcongr; linarith [show 0 ≤ ‖zeta w η‖ / ‖zeta w ξ‖ by positivity]

end HalfStrip.FreeTail.Mul
