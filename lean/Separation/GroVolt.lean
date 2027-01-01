/-
A bound for the solutions of `g'' = -(z² + q) g - r` on an interval of length `2π` that is uniform for large `z`.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds

namespace Separation.Volt

open Set Complex

/-- One factor: `f' = i ε z f + b` with `|b| ≤ c e^{yt}`. -/
lemma factor {ω : ℂ} {y c A θ : ℝ} (h1 : -y ≤ ω.re) (h2 : ω.re ≤ y) (hc : 0 ≤ c) (hA : 0 ≤ A) {f b : ℝ → ℂ} (hf : ∀ t : ℝ, HasDerivAt f (ω * f t + b t) t) (h0 : ‖f 0‖ ≤ A)
    (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hb : ∀ t ∈ Icc 0 θ, ‖b t‖ ≤ c * Real.exp (y * t)) : ‖f θ‖ ≤ (A + 2 * Real.pi * c) * Real.exp (y * θ) := by
  have hy : 0 ≤ y := by linarith
  have d1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp (-(ω * t)) * f t) (cexp (-(ω * t)) * b t) t := fun t => by
    have e1 : HasDerivAt (fun t : ℝ => -(ω * (t : ℂ))) (-(ω * 1)) t := ((ofRealCLM.hasDerivAt (x := t)).const_mul ω).neg
    refine (e1.cexp.mul (hf t)).congr_deriv ?_
    ring
  have ne : ∀ t : ℝ, ‖cexp (-(ω * t))‖ = Real.exp (-(ω.re * t)) := fun t => by rw [norm_exp]; simp
  have b1 : ∀ t ∈ Ico 0 θ, ‖cexp (-(ω * t)) * b t‖ ≤ c * Real.exp ((y - ω.re) * θ) := fun t ht => by
    rw [norm_mul, ne]
    calc _ ≤ Real.exp (-(ω.re * t)) * (c * Real.exp (y * t)) := mul_le_mul_of_nonneg_left (hb t (Ico_subset_Icc_self ht)) (Real.exp_pos _).le
      _ = c * Real.exp ((y - ω.re) * t) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2.le (by linarith))) hc
  have k := norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ => (d1 t).hasDerivWithinAt) b1 θ ⟨hθ.1, le_rfl⟩
  simp only [ofReal_zero, mul_zero, neg_zero, exp_zero, one_mul, sub_zero] at k
  have k2 : Real.exp (-(ω.re * θ)) * ‖f θ‖ ≤ A + c * Real.exp ((y - ω.re) * θ) * θ := by
    rw [← ne, ← norm_mul]
    have := norm_sub_norm_le (cexp (-(ω * θ)) * f θ) (f 0)
    linarith
  have e2 : ‖f θ‖ = Real.exp (ω.re * θ) * (Real.exp (-(ω.re * θ)) * ‖f θ‖) := by rw [← mul_assoc, ← Real.exp_add]; simp
  rw [e2]
  refine (mul_le_mul_of_nonneg_left k2 (Real.exp_pos _).le).trans ?_
  have e3 : Real.exp (ω.re * θ) * (c * Real.exp ((y - ω.re) * θ) * θ) = c * θ * Real.exp (y * θ) := by
    rw [show Real.exp (ω.re * θ) * (c * Real.exp ((y - ω.re) * θ) * θ) = c * θ * (Real.exp (ω.re * θ) * Real.exp ((y - ω.re) * θ)) by ring, ← Real.exp_add]
    congr 2; ring
  have e4 : Real.exp (ω.re * θ) ≤ Real.exp (y * θ) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h2 hθ.1)
  rw [mul_add, e3, add_mul]
  refine add_le_add ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left e4 hA)) ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  nlinarith [hθ.2]

/-- **The bound.** -/
theorem volt {z : ℂ} {Q D A : ℝ} (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hA : 0 ≤ A) (hz0 : 0 < ‖z‖) (hz : 4 * Real.pi * Q ≤ ‖z‖) (hy : 0 ≤ z.im) {g g₁ q r : ℝ → ℂ} (hg : ∀ t, HasDerivAt g (g₁ t) t)
    (hg1 : ∀ t, HasDerivAt g₁ (-(z ^ 2 + q t) * g t - r t) t) (hq : ∀ t ∈ Icc 0 (2 * Real.pi), ‖q t‖ ≤ Q) (hr : ∀ t ∈ Icc 0 (2 * Real.pi), ‖r t‖ ≤ D * Real.exp (z.im * t))
    (h1 : ‖g₁ 0 + I * z * g 0‖ ≤ A) (h2 : ‖g₁ 0 - I * z * g 0‖ ≤ A) :
    ∀ t ∈ Icc 0 (2 * Real.pi), ‖g t‖ ≤ 2 * (A + 2 * Real.pi * D) / ‖z‖ * Real.exp (z.im * t) ∧ ‖g₁ t‖ ≤ 2 * (A + 2 * Real.pi * D) * Real.exp (z.im * t) := by
  have hπ := Real.pi_pos
  have cg : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (show (0 : ℝ) ≤ 2 * Real.pi by positivity)) (f := fun t => ‖g t‖ * Real.exp (-(z.im * t))) (by fun_prop)
  set S := ‖g t₀‖ * Real.exp (-(z.im * t₀)) with hS
  have S0 : 0 ≤ S := by positivity
  have gS : ∀ t ∈ Icc 0 (2 * Real.pi), ‖g t‖ ≤ S * Real.exp (z.im * t) := fun t ht => by
    have := mul_le_mul_of_nonneg_right (hmax ht) (Real.exp_pos (z.im * t)).le
    dsimp only at this
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  set c := Q * S + D with hc
  have c0 : 0 ≤ c := by positivity
  have hb : ∀ t ∈ Icc 0 (2 * Real.pi), ‖-(q t * g t) - r t‖ ≤ c * Real.exp (z.im * t) := fun t ht => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, hc, add_mul]
    refine add_le_add ?_ (hr t ht)
    rw [mul_assoc]; exact mul_le_mul (hq t ht) (gS t ht) (norm_nonneg _) hQ
  have re1 : (I * z).re = -z.im := by simp
  have I2 : I ^ 2 = -1 := I_sq
  have v : ∀ θ ∈ Icc 0 (2 * Real.pi), ‖g₁ θ + I * z * g θ‖ ≤ (A + 2 * Real.pi * c) * Real.exp (z.im * θ) := fun θ hθ =>
    factor (ω := I * z) (f := fun t => g₁ t + I * z * g t) (b := fun t => -(q t * g t) - r t) (by rw [re1]) (by rw [re1]; linarith) c0 hA (fun t =>
      ((hg1 t).add ((hg t).const_mul (I * z))).congr_deriv (by linear_combination (-z ^ 2 * g t) * I2)) h1 hθ fun t ht => hb t ⟨ht.1, ht.2.trans hθ.2⟩
  have w : ∀ θ ∈ Icc 0 (2 * Real.pi), ‖g₁ θ - I * z * g θ‖ ≤ (A + 2 * Real.pi * c) * Real.exp (z.im * θ) := fun θ hθ =>
    factor (ω := -(I * z)) (f := fun t => g₁ t - I * z * g t) (b := fun t => -(q t * g t) - r t) (by rw [neg_re, re1]; linarith) (by rw [neg_re, re1, neg_neg]) c0 hA (fun t =>
      ((hg1 t).sub ((hg t).const_mul (I * z))).congr_deriv (by linear_combination (-z ^ 2 * g t) * I2)) h2 hθ fun t ht => hb t ⟨ht.1, ht.2.trans hθ.2⟩
  have g2 : ∀ θ ∈ Icc 0 (2 * Real.pi), ‖z‖ * ‖g θ‖ ≤ (A + 2 * Real.pi * c) * Real.exp (z.im * θ) := fun θ hθ => by
    have e : 2 * (I * z * g θ) = (g₁ θ + I * z * g θ) - (g₁ θ - I * z * g θ) := by ring
    have h3 := congrArg norm e
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_two] at h3
    linarith [norm_sub_le (g₁ θ + I * z * g θ) (g₁ θ - I * z * g θ), v θ hθ, w θ hθ]
  have g3 : ∀ θ ∈ Icc 0 (2 * Real.pi), ‖g₁ θ‖ ≤ (A + 2 * Real.pi * c) * Real.exp (z.im * θ) := fun θ hθ => by
    have e : 2 * g₁ θ = (g₁ θ + I * z * g θ) + (g₁ θ - I * z * g θ) := by ring
    have h3 := congrArg norm e
    rw [norm_mul, Complex.norm_two] at h3
    linarith [norm_add_le (g₁ θ + I * z * g θ) (g₁ θ - I * z * g θ), v θ hθ, w θ hθ]
  -- the bound of `S`
  have S1 : ‖z‖ * S ≤ A + 2 * Real.pi * c := by
    have := mul_le_mul_of_nonneg_right (g2 t₀ ht₀) (Real.exp_pos (-(z.im * t₀))).le
    rw [mul_assoc (A + _), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, mul_assoc] at this
    exact this
  have S2 : 2 * Real.pi * (Q * S) ≤ A + 2 * Real.pi * D := by
    have : 4 * Real.pi * Q * S ≤ ‖z‖ * S := mul_le_mul_of_nonneg_right hz S0
    rw [hc] at S1
    nlinarith
  have S3 : A + 2 * Real.pi * c ≤ 2 * (A + 2 * Real.pi * D) := by rw [hc]; linarith
  intro t ht
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hz0, mul_comm]
    exact (g2 t ht).trans (mul_le_mul_of_nonneg_right S3 (Real.exp_pos _).le)
  · exact (g3 t ht).trans (mul_le_mul_of_nonneg_right S3 (Real.exp_pos _).le)

end Separation.Volt
