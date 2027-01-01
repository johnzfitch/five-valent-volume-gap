/-
The transform, part 5: the sines and the cosines of the frequencies `R / 2`, `R` of one parity, are complete on `(0, π)`: an integrable function with the coefficients zero vanishes.
The products with the powers of `cos t` have zero integrals, and the polynomials in `cos t` are dense.
-/
import Mathlib

namespace WaveTransform.Basis

open MeasureTheory Set Filter Topology

variable {f w : ℝ → ℝ}

theorem of_pow (hf : IntegrableOn f (Ioo 0 Real.pi)) (hw : Continuous w) (h0 : ∀ t ∈ Ioo 0 Real.pi, w t ≠ 0)
    (h : ∀ n : ℕ, ∫ t in Ioo 0 Real.pi, f t * (w t * Real.cos t ^ n) = 0) : ∀ᵐ t ∂volume.restrict (Ioo 0 Real.pi), f t = 0 := by
  have bdd : ∀ {φ : ℝ → ℝ}, Continuous φ → IntegrableOn (fun t => f t * φ t) (Ioo 0 Real.pi) := fun {φ} hφ => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn hφ.continuousOn
    refine Integrable.mul_bdd (c := C) hf hφ.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hC t (Ioo_subset_Icc_self ht)
  have hfw := bdd hw
  have hp : ∀ p : Polynomial ℝ, ∫ t in Ioo 0 Real.pi, f t * w t * p.eval (Real.cos t) = 0 := by
    intro p
    have hc : ∀ q : Polynomial ℝ, Continuous fun t => w t * q.eval (Real.cos t) := fun q => hw.mul (q.continuous.comp Real.continuous_cos)
    simp only [mul_assoc]
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, mul_add]
      rw [integral_add (bdd (hc p)) (bdd (hc q)), hp, hq, add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial]
      rw [show (fun t => f t * (w t * (a * Real.cos t ^ n))) = fun t => a * (f t * (w t * Real.cos t ^ n)) by ext t; ring, integral_const_mul, h, mul_zero]
  have hg : ∀ g : ℝ → ℝ, Continuous g → ∫ t in Ioo 0 Real.pi, f t * w t * g t = 0 := by
    intro g hg
    set J := ∫ t in Ioo 0 Real.pi, |f t * w t|
    have hJ : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
    obtain ⟨p, hpp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun x => g (Real.arccos x)) (hg.comp Real.continuous_arccos).continuousOn (ε / (J + 1)) (by positivity)
    have hi : ∀ {φ : ℝ → ℝ}, Continuous φ → IntegrableOn (fun t => f t * w t * φ t) (Ioo 0 Real.pi) := fun {φ} hφ => by
      have c : Continuous fun t => w t * φ t := hw.mul hφ
      simpa only [mul_assoc] using bdd c
    have e : ∫ t in Ioo 0 Real.pi, f t * w t * g t = ∫ t in Ioo 0 Real.pi, f t * w t * (g t - p.eval (Real.cos t)) := by
      simp only [mul_sub]
      have c : Continuous fun t => p.eval (Real.cos t) := p.continuous.comp Real.continuous_cos
      rw [integral_sub (hi hg) (hi c), hp, sub_zero]
    rw [e, zero_add, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun t => ε / (J + 1) * |f t * w t|) (hfw.abs.const_mul _) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have := hpp (Real.cos t) ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
      rw [Real.arccos_cos ht.1.le ht.2.le, abs_sub_comm] at this
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      gcongr
    · rw [integral_const_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
  have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := fun t => f t * w t) hfw.locallyIntegrableOn fun g h1 _ h3 => by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 Real.pi) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (h3 h), zero_smul]]
    simpa [mul_comm] using hg g h1.continuous
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hz] with t h1 h2
  exact (mul_eq_zero.1 (h1 h2)).resolve_right (h0 t h2)

variable {P : Prop}

theorem powers (hf : IntegrableOn f (Ioo 0 Real.pi)) (T : ℝ → ℝ) (hT : Continuous T) (h2 : ∀ x y, 2 * Real.cos y * T x = T (x + y) + T (x - y))
    (h : ∀ R : ℤ, (Even R ↔ P) → ∫ t in Ioo 0 Real.pi, f t * T (R / 2 * t) = 0) (n : ℕ) :
    ∀ R : ℤ, (Even R ↔ P) → ∫ t in Ioo 0 Real.pi, f t * (T (R / 2 * t) * Real.cos t ^ n) = 0 := by
  have bdd : ∀ {φ : ℝ → ℝ}, Continuous φ → IntegrableOn (fun t => f t * φ t) (Ioo 0 Real.pi) := fun {φ} hφ => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn hφ.continuousOn
    refine Integrable.mul_bdd (c := C) hf hφ.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hC t (Ioo_subset_Icc_self ht)
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro R hR
    have h3 : (fun t => f t * (T (R / 2 * t) * Real.cos t ^ (n + 1))) =
        fun t => (f t * (T (((R + 2 : ℤ) : ℝ) / 2 * t) * Real.cos t ^ n) + f t * (T (((R - 2 : ℤ) : ℝ) / 2 * t) * Real.cos t ^ n)) / 2 := by
      ext t
      have := h2 (R / 2 * t) t
      rw [show ((R + 2 : ℤ) : ℝ) / 2 * t = R / 2 * t + t by push_cast; ring, show ((R - 2 : ℤ) : ℝ) / 2 * t = R / 2 * t - t by push_cast; ring, pow_succ]
      linear_combination (f t * Real.cos t ^ n / 2) * this
    rw [h3, integral_div, integral_add (bdd (by fun_prop)) (bdd (by fun_prop)), ih _ (by rw [← hR]; simp [Int.even_add]), ih _ (by rw [← hR]; simp [Int.even_sub])]
    simp

/-- The sines are complete. -/
theorem sines (hf : IntegrableOn f (Ioo 0 Real.pi)) (h : ∀ R : ℕ, 0 < R → (Even R ↔ P) → ∫ t in Ioo 0 Real.pi, f t * Real.sin (R / 2 * t) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 Real.pi), f t = 0 := by
  have h' : ∀ R : ℤ, (Even R ↔ P) → ∫ t in Ioo 0 Real.pi, f t * Real.sin (R / 2 * t) = 0 := by
    intro R hR
    obtain ⟨n, rfl | rfl⟩ := R.eq_nat_or_neg
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simpa using h n hn (by simpa using hR)
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have := h n hn (by simpa using hR)
        simpa [neg_div, integral_neg] using this
  have hp := powers hf Real.sin Real.continuous_sin (fun x y => by rw [Real.sin_add, Real.sin_sub]; ring) h'
  by_cases hP : P
  · refine of_pow (w := fun t => Real.sin (((2 : ℤ) : ℝ) / 2 * t)) hf (by fun_prop) (fun t ht => ?_) fun n => hp n 2 (by simp [hP])
    push_cast
    rw [div_self two_ne_zero, one_mul]
    exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  · refine of_pow (w := fun t => Real.sin (((1 : ℤ) : ℝ) / 2 * t)) hf (by fun_prop) (fun t ht => ?_) fun n => hp n 1 (by simp [hP])
    push_cast
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.1, ht.2])).ne'

/-- The cosines are complete, with the constant in the case of even `R`. -/
theorem cosines (hf : IntegrableOn f (Ioo 0 Real.pi)) (h : ∀ R : ℕ, (Even R ↔ P) → ∫ t in Ioo 0 Real.pi, f t * Real.cos (R / 2 * t) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 Real.pi), f t = 0 := by
  have h' : ∀ R : ℤ, (Even R ↔ P) → ∫ t in Ioo 0 Real.pi, f t * Real.cos (R / 2 * t) = 0 := by
    intro R hR
    obtain ⟨n, rfl | rfl⟩ := R.eq_nat_or_neg
    · simpa using h n (by simpa using hR)
    · have := h n (by simpa using hR)
      simpa [neg_div] using this
  have hp := powers hf Real.cos Real.continuous_cos (fun x y => by rw [Real.cos_add, Real.cos_sub]; ring) h'
  by_cases hP : P
  · refine of_pow (w := fun t => Real.cos (((0 : ℤ) : ℝ) / 2 * t)) hf (by fun_prop) (fun t ht => by simp) fun n => hp n 0 (by simp [hP])
  · refine of_pow (w := fun t => Real.cos (((1 : ℤ) : ℝ) / 2 * t)) hf (by fun_prop) (fun t ht => ?_) fun n => hp n 1 (by simp [hP])
    push_cast
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.1, ht.2]⟩).ne'

end WaveTransform.Basis
