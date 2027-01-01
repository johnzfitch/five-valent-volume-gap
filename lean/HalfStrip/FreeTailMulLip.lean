/-
The general reduction for multipliers on `L²(⟨U⟩ dU)`: a bound for the variation of the symbol gives a bound for the multiplier.
-/
import HalfStrip.FreeTailMulDouble

namespace HalfStrip.FreeTail.Mul

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal

theorem one_le_bra (U : ℝ) : 1 ≤ bra U := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg U])

theorem abs_le_bra (U : ℝ) : |U| ≤ bra U := Real.abs_le_sqrt (by linarith)

theorem bra_le (U : ℝ) : bra U ≤ 1 + |U| :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [abs_nonneg U, sq_abs U]⟩

theorem enorm_sq_real (x : ℝ) : ‖(x : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The constant in front of the variation of the symbol. -/
noncomputable def cinv : ℝ := (cst⁻¹).toReal

theorem ofReal_cinv : ENNReal.ofReal cinv = cst⁻¹ := ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 cst_ne_zero)

theorem cinv_nonneg : 0 ≤ cinv := ENNReal.toReal_nonneg

/-- A bound for the variation of the symbol gives a bound for the multiplier. -/
theorem mul_bound {a : ℝ → ℂ} (ha : Measurable a) {A R : ℝ} (hA : ∀ ξ, ‖a ξ‖ ≤ A) (hR : 0 ≤ R) {g u : ℝ → ℝ} (h : IsMul a g u)
    (hv : ∀ B : L2, (B =ᵐ[volume] fun U => (g U : ℂ)) →
      ∫⁻ η, ‖(𝓕 B : L2) η‖ₑ ^ 2 * var a η ≤ ENNReal.ofReal R * ∫⁻ U, ENNReal.ofReal (bra U * g U ^ 2)) :
    ∫⁻ U, ENNReal.ofReal (bra U * u U ^ 2) ≤ ENNReal.ofReal (3 * A ^ 2 + 2 * cinv * R) * ∫⁻ U, ENNReal.ofReal (bra U * g U ^ 2) := by
  obtain ⟨B, B', hB, hB', hF⟩ := h
  have h0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hcv := cinv_nonneg
  set G := ∫⁻ U, ENNReal.ofReal (bra U * g U ^ 2)
  have g1 : ∫⁻ U, ‖B U‖ₑ ^ 2 ≤ G := by
    refine lintegral_mono_ae ?_
    filter_upwards [hB] with U e
    rw [e, enorm_sq_real]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [one_le_bra U, sq_nonneg (g U)]
  have g2 : ∫⁻ U, ‖U‖ₑ * ‖B U‖ₑ ^ 2 ≤ G := by
    refine lintegral_mono_ae ?_
    filter_upwards [hB] with U e
    rw [e, enorm_sq_real, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [abs_le_bra U, sq_nonneg (g U)]
  have u0 : ∫⁻ U, ENNReal.ofReal (bra U * u U ^ 2) ≤ (∫⁻ U, ‖B' U‖ₑ ^ 2) + ∫⁻ U, ‖U‖ₑ * ‖B' U‖ₑ ^ 2 := by
    have := L2.meas B'
    rw [← lintegral_add_left (by fun_prop)]
    refine lintegral_mono_ae ?_
    filter_upwards [hB'] with U e
    rw [e, enorm_sq_real, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [bra_le U, sq_nonneg (u U)]
  have u1 : ∫⁻ U, ‖B' U‖ₑ ^ 2 ≤ ENNReal.ofReal (A ^ 2) * G := by
    refine le_trans ?_ (mul_le_mul_right g1 _)
    have := L2.meas (𝓕 B : L2)
    rw [← lintegral_sq, ← lintegral_sq B, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono_ae ?_
    filter_upwards [hF] with ξ e
    rw [e, enorm_mul, mul_pow]
    refine mul_le_mul_left ?_ _
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hA ξ) 2)
  have u2 : ∫⁻ U, ‖U‖ₑ * ‖B' U‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * A ^ 2 + 2 * cinv * R) * G := by
    have e := dbl_mul ha (L2.meas (𝓕 B : L2)) hA hF
    rw [dbl_fourier, dbl_fourier] at e
    have e1 : cst⁻¹ * (cst * ∫⁻ U, ‖U‖ₑ * ‖B' U‖ₑ ^ 2) = ∫⁻ U, ‖U‖ₑ * ‖B' U‖ₑ ^ 2 := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel cst_ne_zero cst_lt_top.ne, one_mul]
    rw [← e1]
    calc _ ≤ cst⁻¹ * (ENNReal.ofReal (2 * A ^ 2) * (cst * G) + 2 * (ENNReal.ofReal R * G)) := by
          refine mul_le_mul_right (e.trans ?_) _
          exact add_le_add (mul_le_mul_right (mul_le_mul_right g2 _) _) (mul_le_mul_right (hv B hB) _)
      _ = (cst⁻¹ * cst) * ENNReal.ofReal (2 * A ^ 2) * G + 2 * cst⁻¹ * ENNReal.ofReal R * G := by ring
      _ = _ := by
          rw [ENNReal.inv_mul_cancel cst_ne_zero cst_lt_top.ne, one_mul, ← ofReal_cinv, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * cinv), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2) (q := cinv)]
          simp [add_mul]
  refine (u0.trans (add_le_add u1 u2)).trans (le_of_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2; ring

/-- The variation of a bounded Lipschitz symbol. -/
theorem var_le {a : ℝ → ℂ} {A Q : ℝ} (hA0 : 0 < A) (hQ0 : 0 < Q) (hA : ∀ ξ, ‖a ξ‖ ≤ A) (hQ : ∀ ξ η, ‖a ξ - a η‖ ≤ Q * |ξ - η|) (η : ℝ) :
    var a η ≤ ENNReal.ofReal (10 * (A * Q)) := by
  rw [var, ← lintegral_add_left_eq_self _ η]
  simp only [add_sub_cancel_left]
  refine lintegral_min (F := fun t => a (η + t) - a η) hA0 hQ0 (fun t => ?_) fun t => ?_
  · refine (norm_sub_le _ _).trans ?_
    linarith [hA (η + t), hA η]
  · simpa using hQ (η + t) η

/-- The mass of the transform is at most the weighted mass. -/
theorem mass_le {B : L2} {g : ℝ → ℝ} (hB : B =ᵐ[volume] fun U => (g U : ℂ)) :
    ∫⁻ η, ‖(𝓕 B : L2) η‖ₑ ^ 2 ≤ ∫⁻ U, ENNReal.ofReal (bra U * g U ^ 2) := by
  rw [lintegral_sq]
  refine lintegral_mono_ae ?_
  filter_upwards [hB] with U e
  rw [e, enorm_sq_real]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [one_le_bra U, sq_nonneg (g U)]

end HalfStrip.FreeTail.Mul
