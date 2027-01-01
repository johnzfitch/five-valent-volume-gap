/-
The double integral `∬ ‖K ξ - K η‖² / (ξ - η)²` for `K = 𝓕 B`: it is a constant times `∫ |U| ‖B U‖²`.
Multipliers on `L²(⟨U⟩ dU)` are reduced to a bound for `∫ ‖K η‖² (∫ |a ξ - a η|² / (ξ - η)² dξ) dη`.
-/
import HalfStrip.FreeTailMulFour

namespace HalfStrip.FreeTail.Mul

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal

/-- The kernel `1 / t²`. -/
noncomputable def ker (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / t ^ 2)

@[fun_prop] theorem measurable_ker : Measurable ker := by unfold ker; fun_prop

/-- The double integral. -/
noncomputable def dbl (K : ℝ → ℂ) : ℝ≥0∞ := ∫⁻ η, ∫⁻ ξ, ‖K ξ - K η‖ₑ ^ 2 * ker (ξ - η)

/-- The inner integral for a symbol. -/
noncomputable def var (a : ℝ → ℂ) (η : ℝ) : ℝ≥0∞ := ∫⁻ ξ, ‖a ξ - a η‖ₑ ^ 2 * ker (ξ - η)

/-- The constant `∫ |e^{-2πih} - 1|² / h² dh`. -/
noncomputable def cst : ℝ≥0∞ := ∫⁻ h, ‖(Real.fourierChar (-h) : ℂ) - 1‖ₑ ^ 2 * ker h

theorem lintegral_ker_Ici {s : ℝ} (hs : 0 < s) : ∫⁻ t in Ici s, ker t = ENNReal.ofReal (1 / s) := by
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  have hi := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hs
  have hv := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hs
  have e : ∀ t ∈ Ioi s, ker t = ENNReal.ofReal (t ^ (-2 : ℝ)) := fun t ht => by
    have : 0 < t := hs.trans ht
    rw [ker, Real.rpow_neg this.le]; norm_num
  rw [setLIntegral_congr_fun measurableSet_Ioi e, ← ofReal_integral_eq_lintegral_ofReal hi, hv]
  · congr 1
    norm_num
    rw [Real.rpow_neg_one]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hs.trans ht).le _

theorem lintegral_ker_abs {s : ℝ} (hs : 0 < s) : ∫⁻ t in {t | s ≤ |t|}, ker t ≤ ENNReal.ofReal (2 / s) := by
  have hsub : {t : ℝ | s ≤ |t|} = Ici s ∪ Neg.neg ⁻¹' Ici s := by
    ext t; simp only [mem_ofPred_eq, mem_union, mem_Ici, mem_preimage, le_abs]
  have h2 : ∫⁻ t in Neg.neg ⁻¹' Ici s, ker t = ∫⁻ t in Ici s, ker t := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage measurableSet_Ici measurable_ker]
    simp [ker]
  rw [hsub]
  refine (lintegral_union_le _ _ _).trans ?_
  rw [h2, lintegral_ker_Ici hs, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq; congr 1; ring

/-- The basic one-dimensional estimate: a bounded Lipschitz difference. -/
theorem lintegral_min {A Q : ℝ} (hA : 0 < A) (hQ : 0 < Q) {F : ℝ → ℂ} (h1 : ∀ t, ‖F t‖ ≤ 2 * A) (h2 : ∀ t, ‖F t‖ ≤ Q * |t|) :
    ∫⁻ t, ‖F t‖ₑ ^ 2 * ker t ≤ ENNReal.ofReal (10 * (A * Q)) := by
  have hs : 0 < A / Q := by positivity
  have hm : MeasurableSet {t : ℝ | A / Q ≤ |t|} := measurableSet_le measurable_const (by fun_prop)
  rw [← lintegral_add_compl _ hm]
  have b1 : ∫⁻ t in {t : ℝ | A / Q ≤ |t|}, ‖F t‖ₑ ^ 2 * ker t ≤ ENNReal.ofReal (4 * A ^ 2) * ENNReal.ofReal (2 / (A / Q)) := by
    refine le_trans ?_ (mul_le_mul_right (lintegral_ker_abs hs) _)
    rw [← lintegral_const_mul _ measurable_ker]
    refine lintegral_mono fun t => mul_le_mul_left ?_ _
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have := pow_le_pow_left₀ (norm_nonneg _) (h1 t) 2
    linarith
  have b2 : ∫⁻ t in {t : ℝ | A / Q ≤ |t|}ᶜ, ‖F t‖ₑ ^ 2 * ker t ≤ ENNReal.ofReal (Q ^ 2) * ENNReal.ofReal (2 * (A / Q)) := by
    have : {t : ℝ | A / Q ≤ |t|}ᶜ ⊆ Icc (-(A / Q)) (A / Q) := fun t ht => by
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at ht
      exact abs_le.1 ht.le
    refine (lintegral_mono_set this).trans ?_
    calc _ ≤ ∫⁻ t in Icc (-(A / Q)) (A / Q), ENNReal.ofReal (Q ^ 2) := by
          refine lintegral_mono fun t => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ker, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have := pow_le_pow_left₀ (norm_nonneg _) (h2 t) 2
          rw [mul_pow, sq_abs] at this
          rcases eq_or_ne t 0 with rfl | ht
          · simp; positivity
          · have : 0 < t ^ 2 := by positivity
            rwa [mul_one_div, div_le_iff₀ this]
      _ = _ := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
          congr 2; ring
  refine (add_le_add b1 b2).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq; congr 1; field_simp; ring

theorem cst_lt_top : cst < ⊤ := by
  refine (lintegral_min (A := 1) (Q := 2 * Real.pi) one_pos (by positivity) (fun t => ?_) fun t => ?_).trans_lt ENNReal.ofReal_lt_top
  · refine (norm_sub_le _ _).trans ?_
    simp; norm_num
  · have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (-t))
    rw [Real.fourierChar_apply]
    rw [mul_comm Complex.I] at this
    refine this.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

theorem cst_ne_zero : cst ≠ 0 := by
  intro h
  rw [cst, lintegral_eq_zero_iff (by fun_prop)] at h
  have : ∀ᵐ t : ℝ, t ∉ Ioo (0 : ℝ) 1 := by
    filter_upwards [h] with t ht h1
    simp only [Pi.zero_apply, mul_eq_zero, ker, ENNReal.ofReal_eq_zero, not_le.2 (show 0 < 1 / t ^ 2 by have := h1.1; positivity), or_false,
      pow_eq_zero_iff two_ne_zero, enorm_eq_zero, sub_eq_zero] at ht
    rw [Real.fourierChar_apply, Complex.exp_eq_one_iff] at ht
    obtain ⟨n, hn⟩ := ht
    have h2 : ((-t : ℝ) : ℂ) = n := by
      have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      apply mul_right_cancel₀ this
      rw [← hn]; push_cast; ring
    have h3 : -t = n := by exact_mod_cast h2
    have h4 : (-1 : ℝ) < n := by rw [← h3]; linarith [h1.2]
    have h5 : (n : ℝ) < 0 := by rw [← h3]; linarith [h1.1]
    have h6 : (-1 : ℤ) < n := by exact_mod_cast h4
    have h7 : n < 0 := by exact_mod_cast h5
    omega
  have h0 := measure_eq_zero_iff_ae_notMem.2 this
  simp at h0

theorem cst_scale (U : ℝ) : ∫⁻ h, ‖(Real.fourierChar (-(h * U)) : ℂ) - 1‖ₑ ^ 2 * ker h = ‖U‖ₑ * cst := by
  rcases eq_or_ne U 0 with rfl | hU
  · simp
  have hm : Measurable fun h : ℝ => ‖(Real.fourierChar (-h) : ℂ) - 1‖ₑ ^ 2 * ker h := by fun_prop
  have h1 := lintegral_map (μ := volume) hm (measurable_mul_const U)
  rw [Real.map_volume_mul_right hU, lintegral_smul_measure] at h1
  have h2 : ∀ h : ℝ, ker h = ENNReal.ofReal (U ^ 2) * ker (h * U) := fun h => by
    rw [ker, ker, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rcases eq_or_ne h 0 with rfl | hh
    · simp
    · field_simp
  calc _ = ∫⁻ h, ENNReal.ofReal (U ^ 2) * (‖(Real.fourierChar (-(h * U)) : ℂ) - 1‖ₑ ^ 2 * ker (h * U)) := by
        refine lintegral_congr fun h => ?_
        rw [h2 h]; ring
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), ← h1, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), cst]
        congr 1
        rw [← ofReal_norm, Real.norm_eq_abs, abs_inv]
        congr 1
        have := abs_pos.2 hU
        rw [← sq_abs]; field_simp

theorem L2.meas (B : L2) : Measurable B := (Lp.stronglyMeasurable B).measurable

/-- The double integral formula. -/
theorem dbl_fourier (B : L2) : dbl (𝓕 B : L2) = cst * ∫⁻ U, ‖U‖ₑ * ‖B U‖ₑ ^ 2 := by
  have hK := L2.meas (𝓕 B : L2)
  have hB := L2.meas B
  calc _ = ∫⁻ η, ∫⁻ h, ‖(𝓕 B : L2) (η + h) - (𝓕 B : L2) η‖ₑ ^ 2 * ker h := by
        refine lintegral_congr fun η => ?_
        rw [← lintegral_add_left_eq_self _ η]
        simp
    _ = ∫⁻ h, ∫⁻ η, ‖(𝓕 B : L2) (η + h) - (𝓕 B : L2) η‖ₑ ^ 2 * ker h := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        unfold Function.uncurry
        fun_prop
    _ = ∫⁻ h, ∫⁻ U, ‖(Real.fourierChar (-(h * U)) : ℂ) - 1‖ₑ ^ 2 * ‖B U‖ₑ ^ 2 * ker h := by
        refine lintegral_congr fun h => ?_
        rw [lintegral_mul_const _ (by fun_prop), lintegral_shift, lintegral_mul_const _ (by fun_prop)]
    _ = ∫⁻ U, ∫⁻ h, ‖(Real.fourierChar (-(h * U)) : ℂ) - 1‖ₑ ^ 2 * ‖B U‖ₑ ^ 2 * ker h := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        unfold Function.uncurry
        fun_prop
    _ = ∫⁻ U, cst * (‖U‖ₑ * ‖B U‖ₑ ^ 2) := by
        refine lintegral_congr fun U => ?_
        calc _ = ∫⁻ h, ‖B U‖ₑ ^ 2 * (‖(Real.fourierChar (-(h * U)) : ℂ) - 1‖ₑ ^ 2 * ker h) :=
              lintegral_congr fun h => by ring
          _ = _ := by rw [lintegral_const_mul _ (by fun_prop), cst_scale]; ring
    _ = _ := lintegral_const_mul _ (by fun_prop)

/-- The product rule for the double integral. -/
theorem dbl_mul {a K K' : ℝ → ℂ} (ha : Measurable a) (hK : Measurable K) {A : ℝ} (hA : ∀ ξ, ‖a ξ‖ ≤ A)
    (h : K' =ᵐ[volume] fun ξ => a ξ * K ξ) :
    dbl K' ≤ ENNReal.ofReal (2 * A ^ 2) * dbl K + 2 * ∫⁻ η, ‖K η‖ₑ ^ 2 * var a η := by
  have hd : Measurable fun η => ∫⁻ ξ, ‖K ξ - K η‖ₑ ^ 2 * ker (ξ - η) := by
    refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ‖K p.2 - K p.1‖ₑ ^ 2 * ker (p.2 - p.1)) ?_
    fun_prop
  have hv : Measurable (var a) := by
    refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ‖a p.2 - a p.1‖ₑ ^ 2 * ker (p.2 - p.1)) ?_
    fun_prop
  have h0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  rw [dbl, dbl, ← lintegral_const_mul _ hd, ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with η hη
  rw [var, ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with ξ hξ
  have key : ‖K' ξ - K' η‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * A ^ 2) * ‖K ξ - K η‖ₑ ^ 2 + 2 * (‖K η‖ₑ ^ 2 * ‖a ξ - a η‖ₑ ^ 2) := by
    have e : K' ξ - K' η = a ξ * (K ξ - K η) + K η * (a ξ - a η) := by rw [hξ, hη]; ring
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h2]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have n1 : ‖K' ξ - K' η‖ ≤ A * ‖K ξ - K η‖ + ‖K η‖ * ‖a ξ - a η‖ := by
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      gcongr
      exact hA ξ
    have n2 := pow_le_pow_left₀ (norm_nonneg _) n1 2
    nlinarith [sq_nonneg (A * ‖K ξ - K η‖ - ‖K η‖ * ‖a ξ - a η‖)]
  refine (mul_le_mul_left key _).trans (le_of_eq ?_)
  ring

end HalfStrip.FreeTail.Mul
