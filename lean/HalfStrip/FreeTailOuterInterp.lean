/-
The outer part of a tail, 2: a linear map which is bounded on `L²(dU)` and on `L²(b² dU)` is bounded on `L²(b dU)`. The proof uses the formula
`2 b = ∫_0^∞ min(1, b²/R²) dR` and the splitting of the function at `b = R`.
-/
import HalfStrip.FreeTailOuterFour

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The weight `min(1, b²/R²)`. -/
noncomputable def cut (b R : ℝ) : ℝ≥0∞ := if b ≤ R then ENNReal.ofReal (b ^ 2 / R ^ 2) else 1

theorem lintegral_cut {b : ℝ} (hb : 0 < b) : ∫⁻ R in Ioi 0, cut b R = 2 * ENNReal.ofReal b := by
  rw [← Ioc_union_Ioi_eq_Ioi hb.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have h1 : ∫⁻ R in Ioc 0 b, cut b R = ENNReal.ofReal b := by
    have : ∀ᵐ R ∂volume.restrict (Ioc 0 b), cut b R = 1 := by
      have hne : ∀ᵐ R : ℝ ∂volume.restrict (Ioc 0 b), R ≠ b := ae_restrict_of_ae (by simp [ae_iff])
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with R hR hn
      rw [cut, ite_eq_right (not_le.mpr (lt_of_le_of_ne hR.2 hn))]
    rw [lintegral_congr_ae this]; simp
  have h2 : ∫⁻ R in Ioi b, cut b R = ENNReal.ofReal b := by
    have : ∫⁻ R in Ioi b, cut b R = ∫⁻ R in Ioi b, ENNReal.ofReal (b ^ 2 * R ^ (-2 : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun R hR => ?_
      have hR' : 0 < R := hb.trans hR
      simp only [cut, ite_eq_left (le_of_lt hR : b ≤ R)]
      rw [Real.rpow_neg hR'.le, div_eq_mul_inv]; norm_num
    rw [this, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hb]
      congr 1
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; field_simp
    · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hb).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with R hR
      have hR' : 0 < R := hb.trans hR
      positivity
  rw [h1, h2, two_mul]

theorem measurable_cut {b : ℝ → ℝ} (hb : Measurable b) : Measurable fun p : ℝ × ℝ => cut (b p.2) p.1 := by
  unfold cut
  refine Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem enorm_add_sq_le (x y : ℂ) : ‖x + y‖ₑ ^ 2 ≤ 2 * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
  have h : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have := norm_add_le x y; nlinarith [norm_nonneg (x + y), sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h

/-- Interpolation between `L²(dU)` and `L²(b² dU)`. -/
theorem interp {b : ℝ → ℝ} (hb : Measurable b) (pos : ∀ U, 0 < b U) {T : (ℝ → ℂ) → ℝ → ℂ} {u : ℝ → ℂ} {A : ℝ≥0∞} (hu : Measurable u)
    (hT : Measurable (T u)) (hT1 : ∀ R, Measurable (T ({U | b U ≤ R}.indicator u))) (hs : ∀ R U, T u U = T ({U | b U ≤ R}.indicator u) U + T ({U | b U ≤ R}ᶜ.indicator u) U)
    (h0 : ∀ R, ∫⁻ U, ‖T ({U | b U ≤ R}ᶜ.indicator u) U‖ₑ ^ 2 ≤ A * ∫⁻ U, ‖{U | b U ≤ R}ᶜ.indicator u U‖ₑ ^ 2)
    (h1 : ∀ R, ∫⁻ U, ENNReal.ofReal (b U ^ 2) * ‖T ({U | b U ≤ R}.indicator u) U‖ₑ ^ 2 ≤
      A * ∫⁻ U, ENNReal.ofReal (b U ^ 2) * ‖{U | b U ≤ R}.indicator u U‖ₑ ^ 2) :
    ∫⁻ U, ENNReal.ofReal (b U) * ‖T u U‖ₑ ^ 2 ≤ 2 * A * ∫⁻ U, ENNReal.ofReal (b U) * ‖u U‖ₑ ^ 2 := by
  have F : ∀ v : ℝ → ℂ, Measurable v → ∫⁻ R in Ioi 0, ∫⁻ U, cut (b U) R * ‖v U‖ₑ ^ 2 = 2 * ∫⁻ U, ENNReal.ofReal (b U) * ‖v U‖ₑ ^ 2 := by
    intro v hv
    rw [lintegral_lintegral_swap]
    · rw [← lintegral_const_mul _ (by fun_prop)]
      congr 1; ext U
      rw [lintegral_mul_const _ (show Measurable fun R => cut (b U) R from (measurable_cut hb).comp (g := fun p : ℝ × ℝ => cut (b p.2) p.1)
        (f := fun R => (R, U)) (by fun_prop)), lintegral_cut (pos U), mul_assoc]
    · exact ((measurable_cut hb).mul (by fun_prop)).aemeasurable
  have key : ∀ R ∈ Ioi (0 : ℝ), ∫⁻ U, cut (b U) R * ‖T u U‖ₑ ^ 2 ≤ 2 * A * ∫⁻ U, cut (b U) R * ‖u U‖ₑ ^ 2 := by
    intro R hR
    have hR : 0 < R := hR
    have hS : MeasurableSet {U | b U ≤ R} := measurableSet_le hb measurable_const
    have hcR : ∀ U, cut (b U) R ≤ 1 := by
      intro U; unfold cut; split_ifs with h
      · rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ (pos U).le h 2
      · exact le_rfl
    have hcR2 : ∀ U, cut (b U) R ≤ ENNReal.ofReal (1 / R ^ 2) * ENNReal.ofReal (b U ^ 2) := by
      intro U; rw [← ENNReal.ofReal_mul (by positivity)]; unfold cut; split_ifs with h
      · exact ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_one_div, mul_comm])
      · rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
        rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact pow_le_pow_left₀ hR.le (not_le.mp h).le 2
    calc ∫⁻ U, cut (b U) R * ‖T u U‖ₑ ^ 2
        ≤ ∫⁻ U, 2 * (ENNReal.ofReal (1 / R ^ 2) * (ENNReal.ofReal (b U ^ 2) * ‖T ({U | b U ≤ R}.indicator u) U‖ₑ ^ 2) +
          ‖T ({U | b U ≤ R}ᶜ.indicator u) U‖ₑ ^ 2) := by
          refine lintegral_mono fun U => ?_
          rw [hs R U]
          refine (mul_le_mul_right (enorm_add_sq_le _ _) _).trans ?_
          rw [mul_left_comm, mul_add]
          refine mul_le_mul_right (add_le_add ?_ ?_) _
          · rw [← mul_assoc]; exact mul_le_mul_left (hcR2 U) _
          · exact mul_le_of_le_one_left (by simp) (hcR U)
      _ = 2 * (ENNReal.ofReal (1 / R ^ 2) * (∫⁻ U, ENNReal.ofReal (b U ^ 2) * ‖T ({U | b U ≤ R}.indicator u) U‖ₑ ^ 2) +
          ∫⁻ U, ‖T ({U | b U ≤ R}ᶜ.indicator u) U‖ₑ ^ 2) := by
          have := hT1 R
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ (by simp)]
      _ ≤ 2 * (ENNReal.ofReal (1 / R ^ 2) * (A * ∫⁻ U, ENNReal.ofReal (b U ^ 2) * ‖{U | b U ≤ R}.indicator u U‖ₑ ^ 2) +
          A * ∫⁻ U, ‖{U | b U ≤ R}ᶜ.indicator u U‖ₑ ^ 2) := by
          gcongr
          · exact h1 R
          · exact h0 R
      _ = 2 * A * ∫⁻ U, (ENNReal.ofReal (1 / R ^ 2) * (ENNReal.ofReal (b U ^ 2) * ‖{U | b U ≤ R}.indicator u U‖ₑ ^ 2) +
          ‖{U | b U ≤ R}ᶜ.indicator u U‖ₑ ^ 2) := by
          have := hu.indicator hS
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ (by simp)]; ring
      _ = _ := by
          congr 2; ext U
          by_cases h : b U ≤ R
          · have h' : U ∉ {U | b U ≤ R}ᶜ := fun hh => hh h
            rw [indicator_of_mem (show U ∈ {U | b U ≤ R} from h), indicator_of_notMem h', cut, ite_eq_left h, ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity), show 1 / R ^ 2 * b U ^ 2 = b U ^ 2 / R ^ 2 by ring]
            simp
          · rw [indicator_of_notMem (show U ∉ {U | b U ≤ R} from h), indicator_of_mem (show U ∈ {U | b U ≤ R}ᶜ from h), cut, ite_eq_right h]
            simp
  have := setLIntegral_mono' (μ := volume) measurableSet_Ioi key
  rw [F _ hT, lintegral_const_mul _ (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => cut (b p.2) p.1 * ‖u p.2‖ₑ ^ 2)
    ((measurable_cut hb).mul (by fun_prop))), F _ hu, mul_left_comm] at this
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).mp this

end HalfStrip.FreeTail.Outer
