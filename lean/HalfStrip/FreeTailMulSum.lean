/-
The critical Hardy inequality: summation over the dyadic neighbourhoods.
-/
import HalfStrip.FreeTailMulHardy

namespace HalfStrip.FreeTail.Mul

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal

/-- The sum of `(n+1)^{-3/2}` over `n + 1 ≥ l`. -/
theorem sum_low {l : ℝ} (hl : 1 ≤ l) : ∑' n : ℕ, ENNReal.ofReal (if l ≤ n + 1 then 1 / ((n + 1) * √(n + 1)) else 0) ≤ ENNReal.ofReal (6 / √l) := by
  have hnn : ∀ n : ℕ, (0 : ℝ) ≤ if l ≤ (n : ℝ) + 1 then 1 / (((n : ℝ) + 1) * √((n : ℝ) + 1)) else 0 := fun n => by split_ifs <;> positivity
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => hnn n]
  apply ENNReal.ofReal_le_ofReal
  have key : ∀ N : ℕ, ∑ n ∈ Finset.range N, (if l ≤ (n : ℝ) + 1 then 1 / (((n : ℝ) + 1) * √((n : ℝ) + 1)) else 0) ≤ 6 / √l - 6 / √(max l (N + 1)) := by
    intro N
    induction N with
    | zero => simp [max_eq_left hl]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      suffices h : (if l ≤ (N : ℝ) + 1 then 1 / (((N : ℝ) + 1) * √((N : ℝ) + 1)) else 0) ≤ 6 / √(max l (N + 1)) - 6 / √(max l ((N + 1 : ℕ) + 1)) by linarith
      split_ifs with h
      · rw [max_eq_right h, max_eq_right (by push_cast; linarith)]
        push_cast
        have p : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
        have q : 0 < √((N : ℝ) + 1 + 1) := Real.sqrt_pos.2 (by linarith)
        have p2 := Real.sq_sqrt (show 0 ≤ (N : ℝ) + 1 by linarith)
        have q2 := Real.sq_sqrt (show 0 ≤ (N : ℝ) + 1 + 1 by linarith)
        set s := √((N : ℝ) + 1)
        set t := √((N : ℝ) + 1 + 1)
        have hst : s ≤ t := Real.sqrt_le_sqrt (by linarith)
        have h1s : 1 ≤ s := Real.one_le_sqrt.2 (by linarith)
        have ht : t ≤ 3 / 2 * s := by
          refine le_of_sq_le_sq ?_ (by positivity)
          nlinarith
        have e : t ^ 2 - s ^ 2 = 1 := by linarith
        rw [← p2, div_sub_div _ _ p.ne' q.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        have f1 : 1 ≤ (t - s) * (5 / 2 * s) := by nlinarith
        have f2 : t * s ≤ 3 / 2 * s ^ 2 := by nlinarith
        have f3 : 3 / 2 * s ^ 2 ≤ 6 * (t - s) * s ^ 3 := by
          have := mul_le_mul_of_nonneg_left f1 (by positivity : 0 ≤ 12 / 5 * s ^ 2)
          nlinarith [sq_nonneg s]
        nlinarith
      · have : √(max l ((N : ℝ) + 1)) ≤ √(max l ((N + 1 : ℕ) + 1)) := Real.sqrt_le_sqrt (max_le_max le_rfl (by push_cast; linarith))
        have p : 0 < √(max l ((N : ℝ) + 1)) := Real.sqrt_pos.2 (lt_max_of_lt_left (by linarith))
        have : 6 / √(max l ((N + 1 : ℕ) + 1)) ≤ 6 / √(max l ((N : ℝ) + 1)) := by gcongr
        linarith
  exact (key N).trans (by linarith [show 0 ≤ 6 / √(max l ((N : ℝ) + 1)) by positivity])

/-- The sum of `2^n` over `2^n < U`. -/
theorem sum_high {U : ℝ} (hU : 0 ≤ U) : ∑' n : ℕ, ENNReal.ofReal (if (2 : ℝ) ^ n < U then 2 ^ n else 0) ≤ ENNReal.ofReal (2 * U) := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by split_ifs <;> positivity]
  apply ENNReal.ofReal_le_ofReal
  have key : ∀ N : ℕ, ∑ n ∈ Finset.range N, (if (2 : ℝ) ^ n < U then (2 : ℝ) ^ n else 0) ≤ min (2 ^ N) (2 * U) := by
    intro N
    induction N with
    | zero => simp [hU]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h0 : (0 : ℝ) < 2 ^ N := by positivity
      have h1 := ih.trans (min_le_left _ _)
      have h2 := ih.trans (min_le_right _ _)
      rw [pow_succ]
      split_ifs with h
      · exact le_min (by linarith) (by linarith)
      · exact le_min (by linarith) (by linarith)
  exact (key N).trans (min_le_right _ _)

/-- One term of the sum. -/
theorem term_le (B : L2) (hB : ∀ᵐ U, U < 1 → B U = 0) (b : ℝ) (n : ℕ) :
    ∫⁻ ξ, ‖(𝓕 B : L2) ξ‖ₑ ^ 2 * (ENNReal.ofReal (2 ^ n / (n + 1) ^ 2) * (Metric.closedBall b ((1 / 2) ^ n)).indicator 1 ξ) ≤
      ∫⁻ U, ((if 1 < U then ENNReal.ofReal (8 * U * √(ell U)) * ENNReal.ofReal (if ell U ≤ n + 1 then 1 / ((n + 1) * √(n + 1)) else 0) else 0)
        + 2 * ENNReal.ofReal (if (2 : ℝ) ^ n < U then 2 ^ n else 0)) * ‖B U‖ₑ ^ 2 := by
  have mB := L2.meas B
  have mF := L2.meas (𝓕 B : L2)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hI : MeasurableSet (Metric.closedBall b ((1 / 2) ^ n)) := Metric.isClosed_closedBall.measurableSet
  have e1 : ∫⁻ ξ, ‖(𝓕 B : L2) ξ‖ₑ ^ 2 * (ENNReal.ofReal (2 ^ n / (n + 1) ^ 2) * (Metric.closedBall b ((1 / 2) ^ n)).indicator 1 ξ)
      = ENNReal.ofReal (2 ^ n / (n + 1) ^ 2) * ∫⁻ ξ in Metric.closedBall b ((1 / 2) ^ n), ‖(𝓕 B : L2) ξ‖ₑ ^ 2 := by
    rw [← lintegral_indicator hI, ← lintegral_const_mul _ (Measurable.indicator (by fun_prop) hI)]
    refine lintegral_congr fun ξ => ?_
    by_cases h : ξ ∈ Metric.closedBall b ((1 / 2) ^ n)
    · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply]; ring
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  rw [e1]
  refine (mul_le_mul_right ((local_mass B hB (2 ^ n) _).trans (add_le_add (mul_le_mul_right (mul_le_mul_right (low_sq (F := fun U => ‖B U‖ₑ) (by fun_prop) n) _) _) le_rfl)) _).trans ?_
  rw [Real.volume_closedBall, mul_add]
  have es : ∀ (U : ℝ) (p q : ℝ≥0∞), (p + q) * ‖B U‖ₑ ^ 2 = p * ‖B U‖ₑ ^ 2 + q * ‖B U‖ₑ ^ 2 := fun _ _ _ => add_mul _ _ _
  simp only [es]
  have m1 : MeasurableSet {U : ℝ | ell U ≤ n + 1} := measurableSet_le (by fun_prop) measurable_const
  have m2 : Measurable fun U : ℝ => ENNReal.ofReal (if ell U ≤ n + 1 then 1 / (((n : ℝ) + 1) * √(n + 1)) else 0) :=
    (Measurable.ite m1 measurable_const measurable_const).ennreal_ofReal
  have m3 : Measurable fun U : ℝ => (if 1 < U then ENNReal.ofReal (8 * U * √(ell U)) * ENNReal.ofReal (if ell U ≤ n + 1 then 1 / (((n : ℝ) + 1) * √(n + 1)) else 0) else 0) :=
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  rw [lintegral_add_left (by fun_prop)]
  refine add_le_add ?_ ?_
  · rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_const_mul _ (Measurable.indicator (by fun_prop) measurableSet_Ioc),
      ← lintegral_const_mul _ (by exact (Measurable.indicator (by fun_prop) measurableSet_Ioc).const_mul _),
      ← lintegral_const_mul _ (by exact ((Measurable.indicator (by fun_prop) measurableSet_Ioc).const_mul _).const_mul _),
      ← lintegral_const_mul _ (by exact (((Measurable.indicator (by fun_prop) measurableSet_Ioc).const_mul _).const_mul _).const_mul _)]
    refine lintegral_mono fun U => ?_
    by_cases h : U ∈ Ioc 1 ((2 : ℝ) ^ n)
    · have h0 : 0 < U := by linarith [h.1]
      have h1 : ell U ≤ n + 1 := by
        refine le_trans ?_ (ell_pow n)
        have := Real.log_le_log h0 h.2
        unfold ell; linarith
      simp only [indicator_of_mem h]
      generalize ‖B U‖ₑ ^ 2 = z
      rw [ite_eq_left h.1, ite_eq_left h1, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
      simp only [← mul_assoc]
      refine mul_le_mul_left ?_ _
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have p : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
      have p2 := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by linarith)
      apply le_of_eq
      rw [one_div, inv_pow]
      set s := √((n : ℝ) + 1)
      rw [← p2]
      field_simp
      ring
    · simp only [indicator_of_notMem h]; simp
  · rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_const_mul _ (Measurable.indicator (by fun_prop) measurableSet_Ioi),
      ← lintegral_const_mul _ (by exact (Measurable.indicator (by fun_prop) measurableSet_Ioi).const_mul _)]
    refine lintegral_mono fun U => ?_
    by_cases h : (2 : ℝ) ^ n < U
    · rw [indicator_of_mem (show U ∈ Ioi ((2 : ℝ) ^ n) from h), ite_eq_left h, ← mul_assoc, mul_comm (ENNReal.ofReal _) 2]
      gcongr
      exact div_le_self (by positivity) (one_le_pow₀ (by linarith))
    · rw [indicator_of_notMem (show U ∉ Ioi ((2 : ℝ) ^ n) from h)]; simp

/-- The critical Hardy inequality. -/
theorem hardy (B : L2) (hB : ∀ᵐ U, U < 1 → B U = 0) (b : ℝ) :
    ∫⁻ ξ, ‖(𝓕 B : L2) ξ‖ₑ ^ 2 * wt b ξ ≤ ENNReal.ofReal 52 * ∫⁻ U, ‖U‖ₑ * ‖B U‖ₑ ^ 2 := by
  have mB := L2.meas B
  have mF := L2.meas (𝓕 B : L2)
  simp only [wt, ← ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun n => ?_]
  swap
  · have : Measurable ((Metric.closedBall b ((1 / 2) ^ n)).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator Metric.isClosed_closedBall.measurableSet
    fun_prop
  refine (ENNReal.tsum_le_tsum fun n => term_le B hB b n).trans ?_
  rw [← lintegral_tsum fun n => ?_]
  swap
  · have m1 : MeasurableSet {U : ℝ | ell U ≤ n + 1} := measurableSet_le (by fun_prop) measurable_const
    have m2 : Measurable fun U : ℝ => ENNReal.ofReal (if ell U ≤ n + 1 then 1 / (((n : ℝ) + 1) * √(n + 1)) else 0) :=
      (Measurable.ite m1 measurable_const measurable_const).ennreal_ofReal
    have m3 : Measurable fun U : ℝ => (if 1 < U then ENNReal.ofReal (8 * U * √(ell U)) * ENNReal.ofReal (if ell U ≤ n + 1 then 1 / (((n : ℝ) + 1) * √(n + 1)) else 0) else 0) :=
      Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
    have m4 : Measurable fun U : ℝ => ENNReal.ofReal (if (2 : ℝ) ^ n < U then 2 ^ n else 0) :=
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const).ennreal_ofReal
    fun_prop
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [hB] with U h
  by_cases h1 : U < 1
  · simp [h h1]
  push Not at h1
  have h0 : 0 < U := by linarith
  have hl := one_le_ell h1
  have hs : 0 < √(ell U) := Real.sqrt_pos.2 (by linarith)
  rw [ENNReal.tsum_mul_right, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
  have a1 : ∑' n : ℕ, (if 1 < U then ENNReal.ofReal (8 * U * √(ell U)) * ENNReal.ofReal (if ell U ≤ n + 1 then 1 / (((n : ℝ) + 1) * √(n + 1)) else 0) else 0)
      ≤ ENNReal.ofReal (48 * U) := by
    calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (8 * U * √(ell U)) * ENNReal.ofReal (if ell U ≤ n + 1 then 1 / (((n : ℝ) + 1) * √(n + 1)) else 0) :=
          ENNReal.tsum_le_tsum fun n => by split_ifs <;> simp
      _ ≤ ENNReal.ofReal (8 * U * √(ell U)) * ENNReal.ofReal (6 / √(ell U)) := by
          rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (sum_low hl) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; norm_num
  refine (add_le_add a1 (mul_le_mul_right (sum_high h0.le) 2)).trans (le_of_eq ?_)
  rw [← ofReal_norm, Real.norm_of_nonneg h0.le, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

end HalfStrip.FreeTail.Mul
