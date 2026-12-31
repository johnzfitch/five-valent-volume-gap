/-
"A Uniform Volume Gap at Equal Weights", Section 2.2: the function `γ(t) = Γ(t + 1) / Γ(t + 1/2)`:
`t + 1/4 ≤ γ(t)² ≤ t + 1/2` for `t ≥ 0`, the sharper ratios on the half-integers, and the half step.
-/
import UniformGap.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Real.Pi.Bounds

namespace UniformGap

lemma gam_pos {t : ℝ} (ht : 0 ≤ t) : 0 < gam t :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))

lemma gam_mul_gam_half {t : ℝ} (ht : 0 ≤ t) : gam t * gam (t + 1 / 2) = t + 1 / 2 := by
  have h1 : Real.Gamma (t + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : Real.Gamma (t + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h3 : Real.Gamma (t + 1 / 2 + 1) = (t + 1 / 2) * Real.Gamma (t + 1 / 2) :=
    Real.Gamma_add_one (by linarith)
  unfold gam
  rw [show t + 1 / 2 + 1 / 2 = t + 1 by ring, h3]
  field_simp

/-- One half step increases `γ`: log-convexity of `Γ`. -/
lemma gam_le_half_step {t : ℝ} (ht : 0 ≤ t) : gam t ≤ gam (t + 1 / 2) := by
  have h1 : 0 < Real.Gamma (t + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (t + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (t + 1 / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := t + 1 / 2)
    (t := t + 1 / 2 + 1) (a := 1 / 2) (b := 1 / 2) (by linarith) (by linarith) (by norm_num)
    (by norm_num) (by norm_num)
  rw [show 1 / 2 * (t + 1 / 2) + 1 / 2 * (t + 1 / 2 + 1) = t + 1 by ring,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul h2.le] at h
  have h' := (Real.le_sqrt h1.le (mul_pos h2 h3).le).1 h
  unfold gam
  rw [show t + 1 / 2 + 1 / 2 = t + 1 by ring, div_le_div_iff₀ h2 h1]
  nlinarith

lemma gam_sq_le {t : ℝ} (ht : 0 ≤ t) : gam t ^ 2 ≤ t + 1 / 2 := by
  rw [← gam_mul_gam_half ht, sq]
  exact mul_le_mul_of_nonneg_left (gam_le_half_step ht) (gam_pos ht).le

lemma gam_add_one {t : ℝ} (ht : 0 ≤ t) : gam (t + 1) * (t + 1 / 2) = (t + 1) * gam t := by
  have h := gam_mul_gam_half ht
  have h' := gam_mul_gam_half (t := t + 1 / 2) (by linarith)
  rw [show t + 1 / 2 + 1 / 2 = t + 1 by ring] at h'
  linear_combination gam t * h' - gam (t + 1) * h

lemma gam_sq_step {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (t + 1 / 4) * gam (t + n) ^ 2 ≤ gam t ^ 2 * (t + n + 1 / 4) := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have hs : 0 ≤ t + n := by positivity
    have h := gam_add_one hs
    push_cast
    rw [show t + ((n : ℝ) + 1) = t + n + 1 by ring]
    generalize t + (n : ℝ) = s at *
    have h2 : gam (s + 1) ^ 2 * (s + 1 / 2) ^ 2 = (s + 1) ^ 2 * gam s ^ 2 := by
      rw [← mul_pow, h, mul_pow]
    have h3 : 0 < (s + 1 / 2) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h3
    calc (t + 1 / 4) * gam (s + 1) ^ 2 * (s + 1 / 2) ^ 2
        = (s + 1) ^ 2 * ((t + 1 / 4) * gam s ^ 2) := by linear_combination (t + 1 / 4) * h2
      _ ≤ (s + 1) ^ 2 * (gam t ^ 2 * (s + 1 / 4)) := by gcongr
      _ ≤ gam t ^ 2 * (s + 1 + 1 / 4) * (s + 1 / 2) ^ 2 := by
        nlinarith [sq_nonneg (gam t)]

lemma le_gam_sq {t : ℝ} (ht : 0 ≤ t) : t + 1 / 4 ≤ gam t ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := exists_nat_gt ((t + 1 / 4) / (t + 1 / 4 - gam t ^ 2))
  rw [div_lt_iff₀ (by linarith)] at hn
  have h1 := gam_sq_step ht n
  have hs : t ≤ t + n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hs0 : 0 ≤ t + n := ht.trans hs
  have hn' : t + 1 / 4 < (t + n) * (t + 1 / 4 - gam t ^ 2) :=
    hn.trans_le (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  generalize t + (n : ℝ) = s at *
  have h2 := gam_mul_gam_half hs0
  have h3 := gam_sq_le (t := s + 1 / 2) (by linarith)
  have h4 : (s + 1 / 2) ^ 2 ≤ gam s ^ 2 * (s + 1) := by
    rw [← h2, mul_pow]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  -- `(t + 1/4) (s + 1/2)² ≤ γ(t)² (s + 1/4) (s + 1)`
  have h5 : (t + 1 / 4) * (s + 1 / 2) ^ 2 ≤ gam t ^ 2 * (s + 1 / 4) * (s + 1) :=
    calc _ ≤ (t + 1 / 4) * (gam s ^ 2 * (s + 1)) := by gcongr
      _ = (t + 1 / 4) * gam s ^ 2 * (s + 1) := by ring
      _ ≤ _ := by gcongr
  nlinarith [mul_pos (show 0 < t + 1 / 4 by linarith) (show 0 < s + 1 by linarith),
    mul_lt_mul_of_pos_right hn' (show 0 < s + 1 by linarith),
    mul_nonneg hs0 (show 0 ≤ t + 1 / 4 - gam t ^ 2 by linarith)]

lemma gam_zero_sq : gam 0 ^ 2 = 1 / Real.pi := by
  unfold gam
  rw [zero_add, zero_add, Real.Gamma_one, Real.Gamma_one_half_eq, div_pow,
    Real.sq_sqrt Real.pi_pos.le, one_pow]

lemma gam_half_sq : gam (1 / 2) ^ 2 = Real.pi / 4 := by
  have h := gam_mul_gam_half (le_refl (0 : ℝ))
  rw [zero_add] at h
  have h2 : gam 0 ^ 2 * gam (1 / 2) ^ 2 = 1 / 4 := by rw [← mul_pow, h]; norm_num
  rw [gam_zero_sq] at h2
  have := Real.pi_pos
  field_simp at h2 ⊢
  linarith

/-- On the half-integers `γ(t)² ≥ (2/π) (t + 1/2)`. -/
lemma ratio_zero (n : ℕ) : (n / 2 + 1 / 2 : ℝ) ≤ Real.pi / 2 * gam (n / 2) ^ 2 := by
  have hp := Real.pi_gt_d2
  rcases n with _ | _ | n
  · rw [Nat.cast_zero, zero_div, gam_zero_sq]; field_simp; norm_num
  · rw [zero_add, Nat.cast_one, gam_half_sq]; nlinarith
  · have := le_gam_sq (t := ((n + 1 + 1 : ℕ) : ℝ) / 2) (by positivity)
    push_cast at *
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- `γ(t)² ≥ (3/4) (t + 1/2)` on the positive half-integers. -/
lemma ratio_one {n : ℕ} (hn : 1 ≤ n) : 3 / 4 * (n / 2 + 1 / 2 : ℝ) ≤ gam (n / 2) ^ 2 := by
  have hp := Real.pi_gt_d2
  rcases n with _ | _ | n
  · omega
  · rw [zero_add, Nat.cast_one, gam_half_sq]; linarith
  · have := le_gam_sq (t := ((n + 1 + 1 : ℕ) : ℝ) / 2) (by positivity)
    push_cast at *
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- `γ(t)² ≥ (5/6) (t + 1/2)` for `t ≥ 1`. -/
lemma ratio_two {t : ℝ} (ht : 1 ≤ t) : 5 / 6 * (t + 1 / 2) ≤ gam t ^ 2 := by
  linarith [le_gam_sq (t := t) (by linarith)]

/-- The half step multiplies `γ` by at most `π/2` on the half-integers. -/
lemma half_step_le (n : ℕ) : gam ((n : ℝ) / 2 + 1 / 2) ≤ Real.pi / 2 * gam (n / 2) := by
  have hg := gam_pos (t := (n : ℝ) / 2) (by positivity)
  refine le_of_mul_le_mul_left ?_ hg
  rw [gam_mul_gam_half (by positivity)]
  linarith [ratio_zero n]

end UniformGap
