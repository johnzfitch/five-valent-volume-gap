/-
Integration of the pointwise bounds: the variation of the logarithmic mean is at most a constant over `L² r`.
-/
import HalfStrip.FreeTailMulVar

namespace HalfStrip.FreeTail.Mul

open MeasureTheory Set Filter
open scoped ENNReal

theorem lintegral_even_le {F : ℝ → ℝ≥0∞} (hF : Measurable F) : ∫⁻ x, F |x| ≤ 2 * ∫⁻ x in Ioi 0, F x := by
  have e1 : ∫⁻ x in Ioi (0 : ℝ), F |x| = ∫⁻ x in Ioi 0, F x :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx => by simp only [abs_of_pos (show 0 < x from hx)]
  have e2 : ∫⁻ x in Iic (0 : ℝ), F |x| = ∫⁻ x in Ioi 0, F x := by
    rw [← e1, setLIntegral_congr (Ioi_ae_eq_Ici (a := (0 : ℝ))),
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage measurableSet_Ici (by fun_prop)]
    simp
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi, e1, e2, two_mul]

theorem lintegral_far {r : ℝ} (hr : 0 < r) :
    ∫⁻ t, (if r ≤ 2 * |t| then ENNReal.ofReal √(|t| / r) * ker t else 0) ≤ ENNReal.ofReal (6 / r) := by
  have hF : Measurable fun t : ℝ => (if r ≤ 2 * t then ENNReal.ofReal √(t / r) * ker t else 0) :=
    Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have h := lintegral_even_le hF
  have hk : ∀ t : ℝ, ker |t| = ker t := fun t => by simp [ker]
  simp only [hk] at h
  refine h.trans ?_
  have hs : 0 < r / 2 := by positivity
  have e : ∫⁻ t in Ioi (0 : ℝ), (if r ≤ 2 * t then ENNReal.ofReal √(t / r) * ker t else 0)
      = ∫⁻ t in Ioi (r / 2), ENNReal.ofReal ((√r)⁻¹ * t ^ (-(3 / 2) : ℝ)) := by
    rw [setLIntegral_congr (Ioi_ae_eq_Ici (a := r / 2)), ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases h1 : r / 2 ≤ t
    · have h0 : 0 < t := hs.trans_le h1
      rw [indicator_of_mem (show t ∈ Ioi 0 from h0), indicator_of_mem (show t ∈ Ici (r / 2) from h1), ite_eq_left (by linarith), ker,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      rw [Real.sqrt_div h0.le, Real.sqrt_eq_rpow t, show (-(3 / 2) : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub h0]
      norm_num
      ring
    · rw [indicator_of_notMem (show t ∉ Ici (r / 2) from h1)]
      by_cases h0 : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h0, ite_eq_right (by linarith)]
      · rw [indicator_of_notMem h0]
  have hi := (integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) hs).const_mul (√r)⁻¹
  rw [e, ← ofReal_integral_eq_lintegral_ofReal hi, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hs]
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [show (-(3 / 2) + 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, Real.sqrt_div hr.le]
    have h2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have hq := Real.sqrt_pos.2 hr
    have hq2 := Real.sq_sqrt hr.le
    have : 2 * ((√r)⁻¹ * (-(√r / √2)⁻¹ / -(1 / 2))) = 4 * √2 / r := by
      rw [← hq2, Real.sqrt_sq hq.le]; field_simp; norm_num
    rw [this]
    gcongr; linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have := Real.rpow_nonneg (hs.trans ht).le (-(3 / 2))
    simp only [Pi.zero_apply]; positivity

theorem lintegral_root {r : ℝ} (hr : 0 < r) : ∫⁻ x : ℝ, ENNReal.ofReal (if |x| ≤ r then √(r / |x|) else 0) ≤ ENNReal.ofReal (4 * r) := by
  have hF : Measurable fun t : ℝ => ENNReal.ofReal (if t ≤ r then √(r / t) else 0) :=
    (Measurable.ite measurableSet_Iic (by fun_prop) measurable_const).ennreal_ofReal
  refine (lintegral_even_le hF).trans ?_
  have e : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (if t ≤ r then √(r / t) else 0) = ∫⁻ t in Ioc 0 r, ENNReal.ofReal (√r * t ^ (-(1 / 2) : ℝ)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t => ?_
    by_cases h0 : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi 0 from h0)]
      by_cases h1 : t ≤ r
      · rw [indicator_of_mem (show t ∈ Ioc 0 r from ⟨h0, h1⟩), ite_eq_left h1, Real.sqrt_div hr.le, Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      · rw [indicator_of_notMem (fun h => h1 h.2), ite_eq_right h1, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem (show t ∉ Ioi 0 from h0), indicator_of_notMem (fun h => h0 h.1)]
  have hi : IntervalIntegrable (fun t : ℝ => √r * t ^ (-(1 / 2) : ℝ)) volume 0 r := (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  rw [e, ← ofReal_integral_eq_lintegral_ofReal hi.1, ← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_const_mul, integral_rpow (by left; norm_num)]
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), ← Real.sqrt_eq_rpow]
    nlinarith [Real.mul_self_sqrt hr.le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have := Real.rpow_nonneg ht.1.le (-(1 / 2))
    simp only [Pi.zero_apply]; positivity

/-- The variation of the logarithmic mean. -/
theorem var_mean {L b y : ℝ} (hL : 0 < L) (hb : 0 ≤ b) (hy : 0 < |(|y| - b)|) :
    var (meanSym L (4 * Real.pi * b)) y ≤ ENNReal.ofReal (1100000 / (L ^ 2 * |(|y| - b)|)) := by
  set r := |(|y| - b)| with hr
  let G1 : ℝ → ℝ≥0∞ := (Metric.ball y (r / 2)).indicator fun _ => ENNReal.ofReal (36 ^ 2 / r ^ 2)
  let G2 : ℝ → ℝ≥0∞ := fun t => if r ≤ 2 * |t| then ENNReal.ofReal √(|t| / r) * ker t else 0
  let J : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (if |t| ≤ r then √(r / |t|) else 0)
  have m2 : Measurable G2 := Measurable.ite (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have mJ : Measurable J := (Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const).ennreal_ofReal
  have m1 : Measurable G1 := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have key : ∀ᵐ x, ‖meanSym L (4 * Real.pi * b) x - meanSym L (4 * Real.pi * b) y‖ₑ ^ 2 * ker (x - y) ≤ ENNReal.ofReal (1 / L ^ 2) *
      (G1 x + (ENNReal.ofReal (96 ^ 2 * 8) * G2 (x - y) + ENNReal.ofReal (96 ^ 2 * 8 / r ^ 2) * (J (x - b) + J (x + b)))) := by
    have n1 : ∀ᵐ x : ℝ, x ≠ b := Measure.ae_ne volume b
    have n2 : ∀ᵐ x : ℝ, x ≠ -b := Measure.ae_ne volume (-b)
    filter_upwards [n1, n2] with x n1 n2
    have hx : 0 < |(|x| - b)| := by
      rw [abs_pos, sub_ne_zero]
      intro h
      rcases abs_choice x with h' | h' <;> rw [h'] at h
      · exact n1 h
      · exact n2 (by linarith)
    set D := ‖meanSym L (4 * Real.pi * b) x - meanSym L (4 * Real.pi * b) y‖ with hD
    have hD0 : 0 ≤ D := norm_nonneg _
    rw [← ofReal_norm, ← hD, ← ENNReal.ofReal_pow hD0, ker, ← ENNReal.ofReal_mul (by positivity)]
    by_cases ht : r ≤ 2 * |x - y|
    · have hf := far_bound hL hb hy hx ht
      have hsp := split_root hx ht hy
      rw [← hD, ← hr] at hf
      rw [← hr] at hsp
      have ht0 : 0 < |x - y| := by linarith
      have n : ∀ s : ℝ, 0 ≤ (if s ≤ r then √(r / s) else 0) := fun s => by split_ifs <;> positivity
      have s0 := add_nonneg (n |x - b|) (n |x + b|)
      set T := (if |x - b| ≤ r then √(r / |x - b|) else 0) + (if |x + b| ≤ r then √(r / |x + b|) else 0) with hS
      have hJ : J (x - b) + J (x + b) = ENNReal.ofReal T := (ENNReal.ofReal_add (n _) (n _)).symm
      refine le_trans ?_ (mul_le_mul_right le_add_self _)
      simp only [G2]
      rw [hJ, ite_eq_left ht, ker, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : (L * D) ^ 2 ≤ 96 ^ 2 * 8 * √(|x - y| / r) + 96 ^ 2 * 2 * T := by linarith
      have h2 : 1 / (x - y) ^ 2 ≤ 4 / r ^ 2 := by
        rw [← sq_abs (x - y), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h3 : 0 < (x - y) ^ 2 := by rw [← sq_abs]; positivity
      calc D ^ 2 * (1 / (x - y) ^ 2) = 1 / L ^ 2 * ((L * D) ^ 2 * (1 / (x - y) ^ 2)) := by field_simp
        _ ≤ 1 / L ^ 2 * ((96 ^ 2 * 8 * √(|x - y| / r) + 96 ^ 2 * 2 * T) * (1 / (x - y) ^ 2)) := by gcongr
        _ = 1 / L ^ 2 * (96 ^ 2 * 8 * (√(|x - y| / r) * (1 / (x - y) ^ 2)) + 96 ^ 2 * 2 * T * (1 / (x - y) ^ 2)) := by ring
        _ ≤ 1 / L ^ 2 * (96 ^ 2 * 8 * (√(|x - y| / r) * (1 / (x - y) ^ 2)) + 96 ^ 2 * 2 * T * (4 / r ^ 2)) := by gcongr
        _ = _ := by ring
    · push Not at ht
      have hn := near_bound hL hb ht
      rw [← hD, ← hr] at hn
      have hmem : x ∈ Metric.ball y (r / 2) := by rw [Metric.mem_ball, Real.dist_eq]; linarith
      refine le_trans ?_ (mul_le_mul_right le_self_add _)
      simp only [G1]
      rw [indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rcases eq_or_ne (x - y) 0 with h0 | h0
      · rw [h0]; norm_num; positivity
      have h3 : 0 < (x - y) ^ 2 := by positivity
      have h1 := pow_le_pow_left₀ (by positivity) hn 2
      rw [div_pow, mul_pow 36, sq_abs] at h1
      calc D ^ 2 * (1 / (x - y) ^ 2) = 1 / L ^ 2 * ((L * D) ^ 2 * (1 / (x - y) ^ 2)) := by field_simp
        _ ≤ 1 / L ^ 2 * (36 ^ 2 * (x - y) ^ 2 / r ^ 2 * (1 / (x - y) ^ 2)) := by gcongr
        _ = _ := by field_simp
  have i1 : ∫⁻ x, G1 x = ENNReal.ofReal (36 ^ 2 / r ^ 2) * ENNReal.ofReal r := by
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const, Real.volume_ball]
    congr 2; ring
  have i2 : ∫⁻ x, G2 (x - y) ≤ ENNReal.ofReal (6 / r) := by
    rw [lintegral_sub_right_eq_self (fun x => G2 x) y]; exact lintegral_far hy
  have i3 : ∫⁻ x, J (x - b) ≤ ENNReal.ofReal (4 * r) := by
    rw [lintegral_sub_right_eq_self (fun x => J x) b]; exact lintegral_root hy
  have i4 : ∫⁻ x, J (x + b) ≤ ENNReal.ofReal (4 * r) := by
    rw [lintegral_add_right_eq_self (fun x => J x) b]; exact lintegral_root hy
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left m1, lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), i1]
  calc _ ≤ ENNReal.ofReal (1 / L ^ 2) * (ENNReal.ofReal (36 ^ 2 / r ^ 2) * ENNReal.ofReal r + (ENNReal.ofReal (96 ^ 2 * 8) * ENNReal.ofReal (6 / r)
        + ENNReal.ofReal (96 ^ 2 * 8 / r ^ 2) * (ENNReal.ofReal (4 * r) + ENNReal.ofReal (4 * r)))) := by gcongr
    _ = ENNReal.ofReal (1 / L ^ 2 * (36 ^ 2 / r ^ 2 * r + (96 ^ 2 * 8 * (6 / r) + 96 ^ 2 * 8 / r ^ 2 * (4 * r + 4 * r)))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have : 1 / L ^ 2 * (36 ^ 2 / r ^ 2 * r + (96 ^ 2 * 8 * (6 / r) + 96 ^ 2 * 8 / r ^ 2 * (4 * r + 4 * r))) = 1033488 / (L ^ 2 * r) := by
          field_simp; norm_num
        rw [this]
        gcongr; norm_num

end HalfStrip.FreeTail.Mul
