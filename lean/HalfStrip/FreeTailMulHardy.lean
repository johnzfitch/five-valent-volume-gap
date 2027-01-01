/-
A critical Hardy inequality: for `B` with support in `U ≥ 1` the integral of `‖𝓕 B‖²` with the weight `1 / (r (1 + log² r))` at a point is at most a
constant times `∫ U ‖B U‖² dU`. The weight is written as a sum over the dyadic neighbourhoods of the point.
-/
import HalfStrip.FreeTailMulDouble

namespace HalfStrip.FreeTail.Mul

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal

/-- The weight at the point `b`. -/
noncomputable def wt (b x : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (2 ^ n / (n + 1) ^ 2) * (Metric.closedBall b ((1 / 2) ^ n)).indicator 1 x

theorem wt_ge {b x : ℝ} {n : ℕ} (h : |x - b| ≤ (1 / 2) ^ n) : ENNReal.ofReal (2 ^ n / (n + 1) ^ 2) ≤ wt b x := by
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
  rw [indicator_of_mem (by rwa [Metric.mem_closedBall, Real.dist_eq])]; simp

theorem enorm_add_sq (x y : ℂ) : ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h2]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- The mass of the transform in a set `I`: the part `U ≤ X` is bounded by the sup norm, the part `U > X` by Plancherel. -/
theorem local_mass (B : L2) (hB : ∀ᵐ U, U < 1 → B U = 0) (X : ℝ) (I : Set ℝ) :
    ∫⁻ ξ in I, ‖(𝓕 B : L2) ξ‖ₑ ^ 2 ≤ 2 * (volume I * (∫⁻ U in Ioc 1 X, ‖B U‖ₑ) ^ 2) + 2 * ∫⁻ U in Ioi X, ‖B U‖ₑ ^ 2 := by
  have hs : MeasurableSet (Ioc 1 X) := measurableSet_Ioc
  have m1 := (Lp.memLp B).indicator hs.nullMeasurableSet
  let B1 : L2 := m1.toLp _
  let B2 : L2 := B - B1
  have e1 : B1 =ᵐ[volume] (Ioc 1 X).indicator B := m1.coeFn_toLp
  have i1 : Integrable B1 := by
    rw [integrable_congr e1, integrable_indicator_iff hs]
    have : IsFiniteMeasure (volume.restrict (Ioc 1 X)) := ⟨by simp⟩
    exact ((Lp.memLp B).restrict _).integrable (by norm_num)
  have hf : (𝓕 B : L2) = 𝓕 B1 + 𝓕 B2 := by
    rw [← FourierTransform.fourier_add]; simp [B2]
  have n1 : ∫⁻ U, ‖B1 U‖ₑ = ∫⁻ U in Ioc 1 X, ‖B U‖ₑ := by
    rw [← lintegral_indicator hs]
    refine lintegral_congr_ae ?_
    filter_upwards [e1] with U h
    rw [h, enorm_indicator_eq_indicator_enorm]
  have n2 : ∫⁻ U, ‖B2 U‖ₑ ^ 2 ≤ ∫⁻ U in Ioi X, ‖B U‖ₑ ^ 2 := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_mono_ae ?_
    filter_upwards [e1, Lp.coeFn_sub B B1, hB, Measure.ae_ne volume (1 : ℝ)] with U h h' h1 h2
    rw [h', Pi.sub_apply, h]
    by_cases h3 : U ∈ Ioc 1 X
    · rw [indicator_of_mem h3]; simp
    · rw [indicator_of_notMem h3, sub_zero]
      rcases lt_or_gt_of_ne h2 with h4 | h4
      · simp [h1 h4]
      · have : U ∈ Ioi X := by
          by_contra h5
          exact h3 ⟨h4, not_lt.1 h5⟩
        rw [indicator_of_mem this]
  have mF1 := L2.meas (𝓕 B1 : L2)
  have mF2 := L2.meas (𝓕 B2 : L2)
  calc _ ≤ ∫⁻ ξ in I, (2 * ‖(𝓕 B1 : L2) ξ‖ₑ ^ 2 + 2 * ‖(𝓕 B2 : L2) ξ‖ₑ ^ 2) := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [Lp.coeFn_add (𝓕 B1 : L2) (𝓕 B2)] with ξ h
        rw [hf, h]; exact enorm_add_sq _ _
    _ = 2 * (∫⁻ ξ in I, ‖(𝓕 B1 : L2) ξ‖ₑ ^ 2) + 2 * ∫⁻ ξ in I, ‖(𝓕 B2 : L2) ξ‖ₑ ^ 2 := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
    _ ≤ _ := by
        refine add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)
        · calc _ ≤ ∫⁻ ξ in I, (∫⁻ U, ‖B1 U‖ₑ) ^ 2 := by
                refine lintegral_mono_ae (ae_restrict_of_ae ?_)
                filter_upwards [fourier_enorm_le B1 i1] with ξ h
                gcongr
            _ = _ := by rw [setLIntegral_const, n1, mul_comm]
        · exact (setLIntegral_le_lintegral _ _).trans ((lintegral_sq B2).le.trans n2)

/-- `1 + log U`. -/
noncomputable def ell (U : ℝ) : ℝ := 1 + Real.log U

theorem one_le_ell {U : ℝ} (hU : 1 ≤ U) : 1 ≤ ell U := by have := Real.log_nonneg hU; unfold ell; linarith

@[fun_prop] theorem measurable_ell : Measurable ell := by unfold ell; fun_prop

theorem ell_pow (n : ℕ) : ell (2 ^ n) ≤ n + 1 := by
  have h : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [ell, Real.log_pow]; nlinarith

theorem lintegral_ell (n : ℕ) : ∫⁻ U in Ioc 1 ((2 : ℝ) ^ n), ENNReal.ofReal (1 / (U * √(ell U))) ≤ ENNReal.ofReal (2 * √(n + 1)) := by
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hd : ∀ U ∈ uIcc (1 : ℝ) (2 ^ n), HasDerivAt (fun U => 2 * √(ell U)) (1 / (U * √(ell U))) U := fun U hU => by
    rw [uIcc_of_le h1] at hU
    have h0 : 0 < U := by linarith [hU.1]
    have h2 : 0 < ell U := by linarith [one_le_ell hU.1]
    have := (((Real.hasDerivAt_log h0.ne').const_add 1).sqrt h2.ne').const_mul 2
    convert! this using 1
    change _ = 2 * (U⁻¹ / (2 * √(ell U)))
    field_simp
  have hc : IntervalIntegrable (fun U => 1 / (U * √(ell U))) volume 1 (2 ^ n) := by
    refine ContinuousOn.intervalIntegrable fun U hU => ContinuousAt.continuousWithinAt ?_
    rw [uIcc_of_le h1] at hU
    have h0 : 0 < U := by linarith [hU.1]
    have h2 : 0 < √(ell U) := Real.sqrt_pos.2 (by linarith [one_le_ell hU.1])
    have h3 : U ≠ 0 := h0.ne'
    have h4 : U * √(ell U) ≠ 0 := by positivity
    have h5 : ContinuousAt ell U := by unfold ell; fun_prop (disch := assumption)
    fun_prop (disch := assumption)
  rw [← ofReal_integral_eq_lintegral_ofReal hc.1, ← intervalIntegral.integral_of_le h1, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc]
  · apply ENNReal.ofReal_le_ofReal
    have := Real.sqrt_le_sqrt (ell_pow n)
    linarith [Real.sqrt_nonneg (ell 1)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with U hU
    have : 0 < U := by linarith [hU.1]
    simp only [Pi.zero_apply]; positivity

/-- Cauchy-Schwarz with the weight `U √(1 + log U)`. -/
theorem low_sq {F : ℝ → ℝ≥0∞} (hF : Measurable F) (n : ℕ) :
    (∫⁻ U in Ioc 1 ((2 : ℝ) ^ n), F U) ^ 2 ≤ ENNReal.ofReal (2 * √(n + 1)) * ∫⁻ U in Ioc 1 ((2 : ℝ) ^ n), ENNReal.ofReal (U * √(ell U)) * F U ^ 2 := by
  have hq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc 1 ((2 : ℝ) ^ n))) Real.HolderConjugate.two_two
    (f := fun U => ENNReal.ofReal √(1 / (U * √(ell U)))) (g := fun U => ENNReal.ofReal √(U * √(ell U)) * F U) (by fun_prop) (by fun_prop)
  have h2 := pow_le_pow_left' h 2
  rw [mul_pow, hq, hq] at h2
  refine le_trans (le_of_eq ?_) (h2.trans ?_)
  · congr 1
    refine setLIntegral_congr_fun measurableSet_Ioc fun U hU => ?_
    have h0 : 0 < U := by linarith [hU.1]
    have h3 : 0 < √(ell U) := Real.sqrt_pos.2 (by linarith [one_le_ell hU.1.le])
    have h4 : 0 < √(U * √(ell U)) := by positivity
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_mul_cancel h4.ne']; simp
  · refine mul_le_mul' (le_trans (le_of_eq ?_) (lintegral_ell n)) (le_of_eq ?_)
    · refine setLIntegral_congr_fun measurableSet_Ioc fun U hU => ?_
      have h0 : 0 < U := by linarith [hU.1]
      simp only [ENNReal.rpow_ofNat]
      rw [← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity)]
    · refine setLIntegral_congr_fun measurableSet_Ioc fun U hU => ?_
      have h0 : 0 < U := by linarith [hU.1]
      simp only [ENNReal.rpow_ofNat]
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity)]

end HalfStrip.FreeTail.Mul
