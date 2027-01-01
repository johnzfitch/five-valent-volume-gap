/-
The real functions in the trace condition: `sin 2πx sinh 2πy` for even and `cos 2πx cosh 2πy` for odd `dn`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue

namespace Separation.Win

open Real

/-- The trigonometric factor. -/
noncomputable def SS (j : ℕ) (x : ℝ) : ℝ := sin (π * (2 * x + j / 2))
/-- The hyperbolic factor. -/
noncomputable def HH (j : ℕ) (y : ℝ) : ℝ := if j = 0 then sinh (2 * π * y) else cosh (2 * π * y)

lemma SS_zero (x : ℝ) : SS 0 x = sin (2 * π * x) := by unfold SS; congr 1; push_cast; ring
lemma SS_one (x : ℝ) : SS 1 x = cos (2 * π * x) := by
  unfold SS; rw [← sin_add_pi_div_two]; congr 1; push_cast; ring

lemma HH_low (j : ℕ) {y : ℝ} (hy : 0 < y) : min 1 y * exp (2 * π * y) / 4 ≤ HH j y := by
  have hπ := pi_gt_three
  have h1 : min 1 y * exp (2 * π * y) / 4 ≤ sinh (2 * π * y) := by
    rw [sinh_eq]
    have e0 := exp_pos (2 * π * y)
    have e1 : exp (-(2 * π * y)) = (exp (2 * π * y))⁻¹ := exp_neg _
    have e2 : 1 + 2 * π * y ≤ exp (2 * π * y) := by linarith [add_one_le_exp (2 * π * y)]
    have k : exp (-(2 * π * y)) ≤ (1 - min 1 y / 2) * exp (2 * π * y) := by
      rw [e1]
      have k1 : (exp (2 * π * y))⁻¹ ≤ (1 + 2 * π * y)⁻¹ := inv_anti₀ (by positivity) e2
      have k2 : (1 + 2 * π * y)⁻¹ ≤ 1 - min 1 y / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        rcases le_total 1 y with h | h
        · rw [min_eq_left h]; nlinarith
        · rw [min_eq_right h]; nlinarith [mul_nonneg hy.le (sub_nonneg.2 h)]
      have k3 : 0 ≤ 1 - min 1 y / 2 := by linarith [min_le_left 1 y]
      have k4 : 1 ≤ exp (2 * π * y) := one_le_exp (by positivity)
      exact (k1.trans k2).trans (le_mul_of_one_le_right k3 k4)
    linarith
  unfold HH
  split_ifs
  · exact h1
  · exact h1.trans (sinh_lt_cosh _).le

lemma HH_diff (j : ℕ) {y₁ y₂ : ℝ} (h0 : 0 ≤ y₂) (h : y₂ ≤ y₁) : |HH j y₁ - HH j y₂| ≤ 2 * π * (y₁ - y₂) * exp (2 * π * y₁) := by
  have hπ := pi_pos
  have b : ∀ t, 0 ≤ t → t ≤ 2 * π * y₁ → |cosh t| ≤ exp (2 * π * y₁) ∧ |sinh t| ≤ exp (2 * π * y₁) := fun t h1 h2 => by
    have e1 : exp t ≤ exp (2 * π * y₁) := exp_le_exp.2 h2
    have e2 : exp (-t) ≤ exp t := exp_le_exp.2 (by linarith)
    have e3 := exp_pos (-t)
    rw [abs_of_pos (cosh_pos t), abs_of_nonneg (sinh_nonneg_iff.2 h1), cosh_eq, sinh_eq]
    constructor <;> linarith
  have key : ∀ f f' : ℝ → ℝ, (∀ t, HasDerivAt f (f' t) t) → (∀ t, 0 ≤ t → t ≤ 2 * π * y₁ → |f' t| ≤ exp (2 * π * y₁)) → |f (2 * π * y₁) - f (2 * π * y₂)| ≤ 2 * π * (y₁ - y₂) * exp (2 * π * y₁) := fun f f' hf hb => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc 0 (2 * π * y₁)) (fun t _ => (hf t).hasDerivWithinAt) (fun t ht => hb t ht.1 ht.2) (convex_Icc _ _)
      (x := 2 * π * y₂) (y := 2 * π * y₁) ⟨by positivity, by gcongr⟩ ⟨by nlinarith, le_rfl⟩
    rw [norm_eq_abs, norm_eq_abs, show 2 * π * y₁ - 2 * π * y₂ = 2 * π * (y₁ - y₂) by ring, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h))] at this
    linarith
  unfold HH
  split_ifs
  · exact key sinh cosh hasDerivAt_sinh fun t h1 h2 => (b t h1 h2).1
  · exact key cosh sinh hasDerivAt_cosh fun t h1 h2 => (b t h1 h2).2

lemma sin_int (t : ℝ) (k : ℤ) : |sin (π * (t - k))| = |sin (π * t)| := by
  rw [mul_sub, mul_comm π (k : ℝ), sin_sub_int_mul_pi, abs_mul]; simp

/-- The nearest zero of the trigonometric factor. -/
lemma SS_near (j : ℕ) (x : ℝ) : ∃ k : ℤ, |4 * x - (2 * k - j : ℤ)| ≤ |SS j x| := by
  set t := 2 * x + (j : ℝ) / 2 with ht
  refine ⟨round t, ?_⟩
  have h1 := abs_sub_round t
  have h2 := mul_abs_le_abs_sin (x := π * (t - round t)) (by rw [abs_mul, abs_of_pos pi_pos]; nlinarith [pi_pos])
  rw [sin_int, abs_mul, abs_of_pos pi_pos, show 2 / π * (π * |t - round t|) = 2 * |t - round t| by field_simp] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [show 4 * x - (2 * round t - j : ℤ) = 2 * (t - round t) by rw [ht]; push_cast; ring, abs_mul, abs_two]

/-- The trigonometric factor is monotone near a zero. -/
lemma SS_diff (j : ℕ) {x₁ x₂ : ℝ} {k : ℤ} (h1 : |4 * x₁ - (2 * k - j : ℤ)| ≤ 1 / 4) (h2 : |4 * x₂ - (2 * k - j : ℤ)| ≤ 1 / 4) : 2 * |x₁ - x₂| ≤ |SS j x₁ - SS j x₂| := by
  have hπ := pi_pos
  unfold SS
  rw [sin_sub_sin, abs_mul, abs_mul, abs_two]
  rw [abs_le] at h1 h2
  push_cast at h1 h2
  have e1 : (π * (2 * x₁ + j / 2) - π * (2 * x₂ + j / 2)) / 2 = π * (x₁ - x₂) := by ring
  have e2 : (π * (2 * x₁ + j / 2) + π * (2 * x₂ + j / 2)) / 2 = π * (x₁ + x₂ + j / 2 - k) + k * π := by ring
  have a1 : |x₁ - x₂| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have a2 : |x₁ + x₂ + j / 2 - k| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have s1 : 2 * |x₁ - x₂| ≤ |sin (π * (x₁ - x₂))| := by
    have := mul_abs_le_abs_sin (x := π * (x₁ - x₂)) (by rw [abs_mul, abs_of_pos hπ]; nlinarith)
    rwa [abs_mul, abs_of_pos hπ, show 2 / π * (π * |x₁ - x₂|) = 2 * |x₁ - x₂| by field_simp] at this
  have s2 : 1 / 2 ≤ |cos (π * (x₁ + x₂ + j / 2 - k) + k * π)| := by
    have e3 : |cos (π * (x₁ + x₂ + j / 2 - k) + k * π)| = |cos (π * (x₁ + x₂ + j / 2 - k))| := by
      rw [cos_add_int_mul_pi, abs_mul]; simp
    rw [e3]
    refine le_trans ?_ (le_abs_self _)
    rw [← cos_abs, ← cos_pi_div_three]
    refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_mul, abs_of_pos hπ]; nlinarith
  rw [e1, e2]
  nlinarith [abs_nonneg (x₁ - x₂), abs_nonneg (sin (π * (x₁ - x₂)))]

lemma sq_other (x : ℝ) : cos (2 * π * x) ^ 2 = 1 - SS 0 x ^ 2 ∧ sin (2 * π * x) ^ 2 = 1 - SS 1 x ^ 2 := by
  rw [SS_zero, SS_one]; constructor <;> nlinarith [sin_sq_add_cos_sq (2 * π * x)]

lemma cosh_low {y : ℝ} (hy : 0 < y) : 1 + 2 * min 1 y ^ 2 ≤ cosh (2 * π * y) := by
  have h1 : 1 + (2 * π * y) ^ 2 / 2 ≤ cosh (2 * π * y) := by
    have e : 2 * π * y = 2 * (π * y) := by ring
    have h : π * y ≤ sinh (π * y) := self_le_sinh_iff.2 (by positivity)
    have h' : (π * y) ^ 2 ≤ sinh (π * y) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    rw [e, cosh_two_mul, cosh_sq]; nlinarith
  have h2 : min 1 y ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (le_min zero_le_one hy.le) (min_le_right _ _) 2
  have h3 : 9 < π ^ 2 := by nlinarith [pi_gt_three]
  nlinarith [sq_nonneg y]

end Separation.Win
