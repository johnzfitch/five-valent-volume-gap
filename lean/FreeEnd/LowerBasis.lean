/-
The lower bound of `form_limit`, part 1: the four scalar bases on `(0, 1)` are complete. A function on `(0, 1)` is extended to `(-2, 2)` by an
even or odd reflection at each end, and Parseval's identity for the Fourier series on the circle of length four gives the identity.
-/
import FreeEnd.UpperScalar

namespace FreeEnd.Lower.Basis

open MeasureTheory Set FreeEnd FreeEnd.Upper

/-- An integral over `(-2, 2)`, folded into `(0, 1)`. -/
theorem fold {G : ℝ → ℂ} (hG : IntervalIntegrable G volume (-2) 2) :
    ∫ x in (-2 : ℝ)..2, G x = ∫ x in (0 : ℝ)..1, (G x + G (-x) + (G (2 - x) + G (x - 2))) := by
  have sub : ∀ a b : ℝ, -2 ≤ a → a ≤ 2 → -2 ≤ b → b ≤ 2 → IntervalIntegrable G volume a b := fun a b h1 h2 h3 h4 =>
    hG.mono_set (by rw [uIcc_of_le (show (-2 : ℝ) ≤ 2 by norm_num)]; exact uIcc_subset_Icc ⟨h1, h2⟩ ⟨h3, h4⟩)
  have a1 := sub (-2) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a2 := sub (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := sub 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a4 := sub 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 : IntervalIntegrable (fun x => G (-x)) volume 0 1 := by
    have := (a2.comp_sub_left 0).symm; norm_num at this; exact this
  have b4 : IntervalIntegrable (fun x => G (2 - x)) volume 0 1 := by
    have := (a4.comp_sub_left 2).symm; norm_num at this; exact this
  have b1 : IntervalIntegrable (fun x => G (x - 2)) volume 0 1 := by
    have := a1.comp_sub_right 2; norm_num at this; exact this
  rw [intervalIntegral.integral_add (a3.add b2) (b4.add b1), intervalIntegral.integral_add a3 b2, intervalIntegral.integral_add b4 b1,
    intervalIntegral.integral_comp_neg, intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_sub_right,
    ← intervalIntegral.integral_add_adjacent_intervals (a1.trans (a2.trans a3)) a4,
    ← intervalIntegral.integral_add_adjacent_intervals (a1.trans a2) a3, ← intervalIntegral.integral_add_adjacent_intervals a1 a2]
  norm_num
  ring

open Classical in
/-- The sign of the reflection at an end. -/
noncomputable def sg (l : Prop) : ℝ := if l then 1 else -1

theorem sg_sq (l : Prop) : sg l * sg l = 1 := by unfold sg; split_ifs <;> norm_num

theorem sg_abs (l : Prop) : |sg l| = 1 := by unfold sg; split_ifs <;> norm_num

/-- The reflected function. -/
noncomputable def ext (l r : Prop) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (if x < 0 then sg l else 1) * if |x| < 1 then f |x| else sg r * f (2 - |x|)

theorem ext_meas (l r : Prop) {f : ℝ → ℝ} (hf : Continuous f) : Measurable (ext l r f) := by
  unfold ext
  refine (Measurable.ite measurableSet_Iio measurable_const measurable_const).mul (Measurable.ite ?_ ?_ ?_)
  · exact measurableSet_lt continuous_abs.measurable measurable_const
  · exact (hf.comp continuous_abs).measurable
  · exact ((hf.comp (continuous_const.sub continuous_abs)).measurable.const_mul _)

theorem ext_bdd (l r : Prop) {f : ℝ → ℝ} (hf : Continuous f) : ∃ B, ∀ x ∈ Ioc (-2 : ℝ) 2, |ext l r f x| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨B, fun x hx => ?_⟩
  have h1 : |x| ≤ 2 := abs_le.2 ⟨hx.1.le, hx.2⟩
  have h0 := abs_nonneg x
  have h2 : |if x < 0 then sg l else 1| = 1 := by split_ifs; exacts [sg_abs l, abs_one]
  unfold ext
  rw [abs_mul, h2, one_mul]
  split_ifs
  · exact hB _ ⟨h0, h1⟩
  · rw [abs_mul, sg_abs, one_mul]; exact hB _ ⟨by linarith, by linarith⟩

/-- The exponential of the circle of length four. -/
noncomputable def E (n : ℤ) (x : ℝ) : ℂ := Complex.exp (((-(Real.pi * (n / 2) * x) : ℝ) : ℂ) * Complex.I)

theorem fourier_eq (n : ℤ) (x : ℝ) : fourier (T := 2 - (-2)) (-n) (x : AddCircle ((2 : ℝ) - (-2))) = E n x := by
  rw [fourier_coe_apply, E]
  congr 1
  push_cast
  ring

theorem E_cont (n : ℤ) : Continuous (E n) := by unfold E; fun_prop

theorem E_eq (n : ℤ) (x : ℝ) : E n x = (Real.cos (Real.pi * (n / 2) * x) : ℂ) - (Real.sin (Real.pi * (n / 2) * x) : ℂ) * Complex.I := by
  rw [E, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

open Classical in
theorem E_sum (l : Prop) (n : ℤ) (x : ℝ) : E n x + sg l * E n (-x) = (if l then 2 else -2 * Complex.I) * (md l (n / 2) x : ℝ) := by
  have h : Real.pi * (n / 2) * -x = -(Real.pi * (n / 2) * x) := by ring
  rw [E_eq, E_eq, h, Real.cos_neg, Real.sin_neg]
  unfold sg md
  split_ifs <;> push_cast <;> ring

theorem E_shift (n : ℤ) (x : ℝ) : E n (x - 2) = (-1 : ℝ) ^ n * E n x := by
  have h : ((-(Real.pi * (n / 2) * (x - 2)) : ℝ) : ℂ) * Complex.I = n * (Real.pi * Complex.I) + ((-(Real.pi * (n / 2) * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [E, h, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, E]
  push_cast; rfl

theorem E_shift' (n : ℤ) (x : ℝ) : E n (2 - x) = (-1 : ℝ) ^ n * E n (-x) := by
  have h : ((-(Real.pi * (n / 2) * (2 - x)) : ℝ) : ℂ) * Complex.I + n * (2 * Real.pi * Complex.I) =
      n * (Real.pi * Complex.I) + ((-(Real.pi * (n / 2) * -x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [E, ← Complex.exp_periodic.int_mul n, h, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, E]
  push_cast; rfl

theorem ext_int (l r : Prop) {f : ℝ → ℝ} (hf : Continuous f) {g : ℝ → ℂ} (hg : Continuous g) :
    IntervalIntegrable (fun x => g x * (ext l r f x : ℝ)) volume (-2) 2 := by
  obtain ⟨B, hB⟩ := ext_bdd l r hf
  rw [intervalIntegrable_iff, uIoc_of_le (by norm_num)]
  refine Integrable.mul_bdd (c := B) ?_ ?_ ?_
  · exact (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · exact (Complex.measurable_ofReal.comp (ext_meas l r hf)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Complex.norm_real]; exact hB x hx

theorem ext_vals (l r : Prop) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ext l r f x = f x ∧ ext l r f (-x) = sg l * f x ∧
    ext l r f (2 - x) = sg r * f x ∧ ext l r f (x - 2) = sg l * (sg r * f x) := by
  obtain ⟨h0, h1⟩ := hx
  have e1 : |x| = x := abs_of_pos h0
  have e2 : |2 - x| = 2 - x := abs_of_pos (by linarith)
  have e3 : |x - 2| = 2 - x := by rw [abs_of_neg (by linarith)]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold ext
  · rw [e1, ite_eq_right (by linarith : ¬x < 0), ite_eq_left h1, one_mul]
  · rw [abs_neg, e1, ite_eq_left (by linarith : -x < 0), ite_eq_left h1]
  · rw [e2, ite_eq_right (by linarith : ¬2 - x < 0), ite_eq_right (by linarith : ¬2 - x < 1), one_mul, sub_sub_cancel]
  · rw [e3, ite_eq_left (by linarith : x - 2 < 0), ite_eq_right (by linarith : ¬2 - x < 1), sub_sub_cancel]

open Classical in
/-- The Fourier coefficients of the reflected function. -/
theorem coeff (l r : Prop) {f : ℝ → ℝ} (hf : Continuous f) (n : ℤ) :
    ‖fourierCoeffOn (show (-2 : ℝ) < 2 by norm_num) (fun x => (ext l r f x : ℂ)) n‖ ^ 2 =
      if sg l * sg r * (-1) ^ n = 1 then (∫ x in (0 : ℝ)..1, f x * md l (n / 2) x) ^ 2 else 0 := by
  have h1 : ∫ x in (-2 : ℝ)..2, E n x * (ext l r f x : ℝ) =
      ((1 + sg l * sg r * (-1) ^ n : ℝ) : ℂ) * ((if l then 2 else -2 * Complex.I) * ((∫ x in (0 : ℝ)..1, f x * md l (n / 2) x : ℝ) : ℂ)) := by
    rw [fold (ext_int l r hf (E_cont n)), ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    obtain ⟨e1, e2, e3, e4⟩ := ext_vals l r f hx
    have h := E_sum l n x
    have hs : ((sg l : ℝ) : ℂ) * sg l = 1 := by exact_mod_cast sg_sq l
    rw [e1, e2, e3, e4, E_shift, E_shift']
    rw [show ((if l then 2 else -2 * Complex.I) * ((f x * md l (n / 2) x : ℝ) : ℂ)) =
      ((if l then 2 else -2 * Complex.I) * (md l (n / 2) x : ℝ)) * f x by push_cast; ring, ← h]
    push_cast
    linear_combination (-(sg r : ℂ) * (-1) ^ n * E n (-x) * f x) * hs
  rw [fourierCoeffOn_eq_integral]
  simp_rw [fourier_eq, smul_eq_mul]
  rw [h1]
  have hn : ((-1 : ℝ) ^ n) = 1 ∨ ((-1 : ℝ) ^ n) = -1 := by
    rcases Int.even_or_odd n with h | h
    · exact .inl h.neg_one_zpow
    · exact .inr h.neg_one_zpow
  have ht : sg l * sg r * (-1) ^ n = 1 ∨ sg l * sg r * (-1) ^ n = -1 := by
    rcases hn with h | h <;> rw [h] <;> unfold sg <;> split_ifs <;> norm_num
  have hl : ‖(if l then 2 else -2 * Complex.I : ℂ)‖ = 2 := by split_ifs <;> simp
  rw [norm_smul, norm_mul, norm_mul, hl, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases ht with h | h <;> rw [h]
  · rw [ite_eq_left rfl, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]; norm_num; ring
  · rw [ite_eq_right (by norm_num)]; norm_num

/-- The number of the first member of each list. -/
noncomputable def del (l r : Prop) : ℕ := by classical exact if l ∧ r then 0 else if l ∨ r then 1 else 2

open Classical in
/-- **Completeness** of the four bases: Parseval's identity for a continuous function on `(0, 1)`. -/
theorem parseval (l r : Prop) {f : ℝ → ℝ} (hf : Continuous f) :
    HasSum (fun j : ℕ => (if 2 * j + del l r = 0 then 1 else 2) * (∫ x in (0 : ℝ)..1, f x * md l (j + del l r / 2) x) ^ 2)
      (∫ x in (0 : ℝ)..1, f x ^ 2) := by
  set a : ℤ → ℝ := fun n => if sg l * sg r * (-1) ^ n = 1 then (∫ x in (0 : ℝ)..1, f x * md l (n / 2) x) ^ 2 else 0 with ha
  have hneg : ∀ n, a (-n) = a n := fun n => by
    have h1 : (-1 : ℝ) ^ (-n) = (-1) ^ n := by rw [zpow_neg, ← inv_zpow]; norm_num
    have h2 : (∫ x in (0 : ℝ)..1, f x * md l ((-n : ℤ) / 2) x) ^ 2 = (∫ x in (0 : ℝ)..1, f x * md l (n / 2) x) ^ 2 := by
      have h3 : ∀ x, md l (((-n : ℤ) : ℝ) / 2) x = sg l * md l (n / 2) x := fun x => by
        have : Real.pi * (((-n : ℤ) : ℝ) / 2) * x = -(Real.pi * (n / 2) * x) := by push_cast; ring
        unfold md sg; rw [this, Real.cos_neg, Real.sin_neg]; split_ifs <;> ring
      simp_rw [h3, show ∀ x, f x * (sg l * md l (n / 2) x) = sg l * (f x * md l (n / 2) x) from fun x => by ring]
      rw [intervalIntegral.integral_const_mul, mul_pow, sq (sg l), sg_sq, one_mul]
    simp only [ha, h1, h2]
  have hL : MemLp (fun x => (ext l r f x : ℂ)) 2 (volume.restrict (Ioc (-2 : ℝ) 2)) := by
    obtain ⟨B, hB⟩ := ext_bdd l r hf
    refine MemLp.of_bound (Complex.measurable_ofReal.comp (ext_meas l r hf)).aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Complex.norm_real]; exact hB x hx
  have hP := hasSum_sq_fourierCoeffOn (show (-2 : ℝ) < 2 by norm_num) hL
  simp only [coeff l r hf] at hP
  have hI : ∫ x in (-2 : ℝ)..2, ‖(ext l r f x : ℂ)‖ ^ 2 = 4 * ∫ x in (0 : ℝ)..1, f x ^ 2 := by
    have h1 : IntervalIntegrable (fun x => ((ext l r f x ^ 2 : ℝ) : ℂ)) volume (-2) 2 := by
      have := (hL.integrable_norm_pow (by norm_num)).ofReal (𝕜 := ℂ)
      rw [intervalIntegrable_iff, uIoc_of_le (by norm_num)]
      refine this.congr (.of_forall fun x => ?_)
      simp
    have h2 := fold h1
    have h3 : ∫ x in (0 : ℝ)..1, (((ext l r f x ^ 2 : ℝ) : ℂ) + ((ext l r f (-x) ^ 2 : ℝ) : ℂ) +
        (((ext l r f (2 - x) ^ 2 : ℝ) : ℂ) + ((ext l r f (x - 2) ^ 2 : ℝ) : ℂ))) = ((4 * ∫ x in (0 : ℝ)..1, f x ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      obtain ⟨e1, e2, e3, e4⟩ := ext_vals l r f hx
      have s1 := sg_sq l
      have s2 := sg_sq r
      rw [e1, e2, e3, e4]
      norm_cast
      linear_combination (f x ^ 2 + sg r ^ 2 * f x ^ 2) * s1 + 2 * f x ^ 2 * s2
    rw [h3, intervalIntegral.integral_ofReal] at h2
    have h4 : ∀ x, ‖(ext l r f x : ℂ)‖ ^ 2 = ext l r f x ^ 2 := fun x => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [h4]
    exact_mod_cast h2
  rw [hI] at hP
  have hP' : HasSum a (∫ x in (0 : ℝ)..1, f x ^ 2) := by
    convert hP using 1
    rw [smul_eq_mul]; ring
  have h1 := (hP'.nat_add_neg).sub (hasSum_ite_eq (0 : ℕ) (a 0))
  rw [add_sub_cancel_right] at h1
  have hd : del l r % 2 = 0 ∧ sg l * sg r = 1 ∨ del l r % 2 = 1 ∧ sg l * sg r = -1 := by
    unfold del sg; by_cases hl : l <;> by_cases hr : r <;> simp [hl, hr]
  have hinj : Function.Injective fun j : ℕ => 2 * j + del l r := fun i j h => by simp only at h; omega
  rw [← hinj.hasSum_iff] at h1
  · convert h1 using 2 with j
    simp only [Function.comp, hneg]
    have h2 : a ((2 * j + del l r : ℕ) : ℤ) = (∫ x in (0 : ℝ)..1, f x * md l (j + del l r / 2) x) ^ 2 := by
      simp only [ha]
      rw [ite_eq_left]
      · congr 5; ext x; congr 2; push_cast; ring
      · rw [zpow_natCast, pow_add, pow_mul]
        rcases hd with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h', (Nat.even_iff.2 h).neg_one_pow]; norm_num
        · rw [h', (Nat.odd_iff.2 h).neg_one_pow]; norm_num
    split_ifs with h3
    · rw [← h2, h3]; simp
    · rw [← h2]; ring
  · intro n hn
    simp only [hneg]
    have h2 : n ≠ 0 → a n = 0 := fun h0 => by
      simp only [ha]
      by_cases h3 : n % 2 = del l r % 2
      · have h4 : n < del l r := by
          by_contra h5
          exact hn ⟨(n - del l r) / 2, by simp only; omega⟩
        have h5 : del l r ≤ 2 := by unfold del; split_ifs <;> norm_num
        omega
      · rw [ite_eq_right]
        rw [zpow_natCast]
        rcases hd with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h', (Nat.odd_iff.2 (by omega)).neg_one_pow]; norm_num
        · rw [h', (Nat.even_iff.2 (by omega)).neg_one_pow]; norm_num
    by_cases h0 : n = 0
    · subst h0
      have h4 : a 0 = 0 := by
        by_cases hl : l
        · by_cases hr : r
          · exact absurd ⟨0, by simp [del, hl, hr]⟩ hn
          · simp only [ha, sg, hl, hr]; norm_num
        · simp [ha, md, hl]
      simp [h4]
    · rw [h2 h0]; simp [h0]

end FreeEnd.Lower.Basis
