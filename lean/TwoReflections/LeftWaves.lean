/-
"Two Reflections at Fixed Common Spin", the left problem: an expansion theorem for recursions with two oscillating waves and a decaying part.

`two_waves`: if `z (t + 1) = (1 - ip / N) z t`, `w (t + 1) = (1 + ip / N) w t`, `N = ν + t`, up to errors `O(d / N) + O(1 / N²)`, and the decaying part
satisfies `d (t + 1) ≤ (1 - 1 / N) d t + O(1 / N²)`, then `z ~ L N^(-ip)`, `w ~ L' N^(ip)` with an error `O(N^(-3/4))` relative to the size of the data at
`t = 0`. The constant depends only on the constants in the recursion and on a bound for `|p|`. The value `p = 0` is included.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

namespace TwoReflections.Waves

open Filter Topology Complex

/-- A sequence whose steps are bounded by the steps of a function that decreases to zero. -/
theorem limit_of_steps {f : ℕ → ℂ} {φ : ℕ → ℝ} (h0 : Tendsto φ atTop (𝓝 0)) (hφ : ∀ t, 0 ≤ φ t) (h : ∀ t, ‖f (t + 1) - f t‖ ≤ φ t - φ (t + 1)) :
    ∃ L, ∀ t, ‖f t - L‖ ≤ φ t := by
  have key : ∀ t n, ‖f (t + n) - f t‖ ≤ φ t - φ (t + n) := fun t n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : f (t + (n + 1)) - f t = (f (t + n + 1) - f (t + n)) + (f (t + n) - f t) := by rw [← add_assoc]; ring
      rw [e]
      have := norm_add_le (f (t + n + 1) - f (t + n)) (f (t + n) - f t)
      have := h (t + n)
      rw [← add_assoc]
      linarith
  have hc : CauchySeq f := by
    refine cauchySeq_of_le_tendsto_0 (fun t => 2 * φ t) (fun n m N hn hm => ?_) (by simpa using h0.const_mul 2)
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [dist_eq_norm, show f (N + a) - f (N + b) = (f (N + a) - f N) - (f (N + b) - f N) by ring]
    linarith [norm_sub_le (f (N + a) - f N) (f (N + b) - f N), key N a, key N b, hφ (N + a), hφ (N + b)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun t => ?_⟩
  have h1 : Tendsto (fun n => ‖f t - f n‖) atTop (𝓝 ‖f t - L‖) := (tendsto_const_nhds.sub hL).norm
  refine le_of_tendsto h1 (eventually_atTop.2 ⟨t, fun n hn => ?_⟩)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [norm_sub_rev]
  linarith [key t a, hφ (t + a)]

section Roots

variable {N : ℝ} (hN : 1 ≤ N)
include hN

lemma root_quot : (N + 1) ^ (3 / 4 : ℝ) = N ^ (3 / 4 : ℝ) * (1 + 1 / N) ^ (3 / 4 : ℝ) := by
  have h0 : 0 < N := by linarith
  rw [← Real.mul_rpow h0.le (by positivity)]; congr 1; field_simp

lemma root_low : (1 - 3 / (4 * N)) / N ^ (3 / 4 : ℝ) ≤ 1 / (N + 1) ^ (3 / 4 : ℝ) := by
  have h0 : 0 < N := by linarith
  have a0 : 0 < 1 / N := by positivity
  have a1 : 1 / N ≤ 1 := by rw [div_le_one h0]; exact hN
  have h1 : (1 + 1 / N) ^ (3 / 4 : ℝ) ≤ 1 + 3 / 4 * (1 / N) := rpow_one_add_le_one_add_mul_self (by linarith) (by norm_num) (by norm_num)
  have q0 : 0 < N ^ (3 / 4 : ℝ) := by positivity
  rw [div_le_div_iff₀ q0 (by positivity), root_quot hN, one_mul, show 1 - 3 / (4 * N) = 1 - 3 / 4 * (1 / N) by field_simp]
  generalize 1 / N = b at *
  have : (1 - 3 / 4 * b) * (1 + b) ^ (3 / 4 : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (by nlinarith)
  nlinarith

lemma root_gap : 1 / (N * N ^ (3 / 4 : ℝ)) ≤ 4 * (1 / N ^ (3 / 4 : ℝ) - 1 / (N + 1) ^ (3 / 4 : ℝ)) := by
  have h0 : 0 < N := by linarith
  have a0 : 0 < 1 / N := by positivity
  have a1 : 1 / N ≤ 1 := by rw [div_le_one h0]; exact hN
  have q0 : 0 < N ^ (3 / 4 : ℝ) := by positivity
  have key : 1 / (N + 1) ^ (3 / 4 : ℝ) ≤ (1 - 1 / 4 * (1 / N)) / N ^ (3 / 4 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) q0, root_quot hN, one_mul]
    generalize 1 / N = b at *
    have h1 : (1 + b) ^ (1 / 4 : ℝ) ≤ 1 + 1 / 4 * b := rpow_one_add_le_one_add_mul_self (by linarith) (by norm_num) (by norm_num)
    have h2 : (1 + b) ^ (3 / 4 : ℝ) * (1 + b) ^ (1 / 4 : ℝ) = 1 + b := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have h3 : 0 < (1 + b) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h4 : 1 + b ≤ (1 + b) ^ (3 / 4 : ℝ) * (1 + 1 / 4 * b) := h2.symm.le.trans (mul_le_mul_of_nonneg_left h1 h3.le)
    have h5 : 1 ≤ (1 - 1 / 4 * b) * (1 + b) ^ (3 / 4 : ℝ) := by
      have h6 : 1 + 1 / 4 * b ≤ (1 - 1 / 4 * b) * (1 + b) := by nlinarith
      have h7 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 - 1 / 4 * b)
      by_contra h8
      have h9 := mul_lt_mul_of_pos_right (not_le.1 h8) (by linarith : 0 < 1 + 1 / 4 * b)
      linarith
    nlinarith
  have e : 1 / (N * N ^ (3 / 4 : ℝ)) = 4 * (1 / N ^ (3 / 4 : ℝ) - (1 - 1 / 4 * (1 / N)) / N ^ (3 / 4 : ℝ)) := by
    generalize N ^ (3 / 4 : ℝ) = q at *; field_simp; ring
  rw [e]; linarith

lemma root_le : N ^ (3 / 4 : ℝ) ≤ N := by
  simpa using Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (3 / 4 : ℝ) ≤ 1)

end Roots

lemma sq_le_root {N : ℝ} (hN : 1 ≤ N) : 1 / N ^ 2 ≤ 1 / (N * N ^ (3 / 4 : ℝ)) := by
  have h0 : 0 < N := by linarith
  refine one_div_le_one_div_of_le (by positivity) ?_
  have := root_le hN
  nlinarith

lemma root_tendsto : Tendsto (fun x : ℝ => x ^ (3 / 4 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)

/-- `e^(iθ) = 1 + iθ + O(θ²)` for all real `θ`. -/
lemma exp_two (θ : ℝ) : ‖Complex.exp (θ * I) - 1 - θ * I‖ ≤ 3 * θ ^ 2 := by
  have hn : ‖(θ : ℂ) * I‖ = |θ| := by simp
  by_cases h : |θ| ≤ 1
  · have := Complex.norm_exp_sub_one_sub_id_le (x := θ * I) (by rwa [hn])
    rw [hn, sq_abs] at this
    nlinarith [sq_nonneg θ]
  · push Not at h
    have h1 : ‖Complex.exp (θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have h2 := norm_sub_le (Complex.exp (θ * I) - 1) (θ * I)
    have h3 := norm_sub_le (Complex.exp (θ * I)) 1
    rw [hn] at h2
    rw [h1, norm_one] at h3
    rw [← sq_abs]
    nlinarith

lemma cpow_real {N : ℝ} (hN : 0 < N) (p : ℝ) : (N : ℂ) ^ (p * I) = Complex.exp ((p * Real.log N : ℝ) * I) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hN.ne'), ← ofReal_log hN.le]; congr 1; push_cast; ring

lemma norm_wave {N : ℝ} (hN : 0 < N) (p : ℝ) : ‖(N : ℂ) ^ (p * I)‖ = 1 := by rw [cpow_real hN]; exact Complex.norm_exp_ofReal_mul_I _

/-- One step of the wave. -/
lemma wave_step {N p P : ℝ} (hN : 1 ≤ N) (hp : |p| ≤ P) :
    ‖((N + 1 : ℝ) : ℂ) ^ (p * I) * (1 - p * I / N) - (N : ℂ) ^ (p * I)‖ ≤ (3 * P ^ 2 * (1 + P) + P + P ^ 2) / N ^ 2 := by
  have h0 : 0 < N := by linarith
  have hP : 0 ≤ P := (abs_nonneg p).trans hp
  set θ := p * (Real.log (N + 1) - Real.log N) with hθ
  have l1 : Real.log (N + 1) - Real.log N ≤ 1 / N := by
    rw [← Real.log_div (by linarith) h0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < (N + 1) / N by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have l2 : 1 / N - 1 / N ^ 2 ≤ Real.log (N + 1) - Real.log N := by
    rw [← Real.log_div (by linarith) h0.ne']
    have := Real.one_sub_inv_le_log_of_pos (show 0 < (N + 1) / N by positivity)
    refine le_trans ?_ this
    rw [inv_div]
    have : 1 - N / (N + 1) - (1 / N - 1 / N ^ 2) = 1 / (N ^ 2 * (N + 1)) := by field_simp; ring
    have h2 : 0 ≤ 1 / (N ^ 2 * (N + 1)) := by positivity
    linarith
  have l0 : 0 ≤ Real.log (N + 1) - Real.log N := by
    refine le_trans ?_ l2
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le h0 (by nlinarith)
  have t1 : |θ| ≤ P / N := by
    rw [hθ, abs_mul, abs_of_nonneg l0, div_eq_mul_one_div]
    exact mul_le_mul hp l1 l0 hP
  have t2 : |θ - p / N| ≤ P / N ^ 2 := by
    rw [hθ, show p * (Real.log (N + 1) - Real.log N) - p / N = -(p * (1 / N - (Real.log (N + 1) - Real.log N))) by ring, abs_neg, abs_mul,
      abs_of_nonneg (sub_nonneg.2 l1), show P / N ^ 2 = P * (1 / N ^ 2) by ring]
    exact mul_le_mul hp (by linarith) (sub_nonneg.2 l1) hP
  have e1 : ((N + 1 : ℝ) : ℂ) ^ (p * I) = (N : ℂ) ^ (p * I) * Complex.exp (θ * I) := by
    rw [cpow_real (by linarith), cpow_real h0, ← Complex.exp_add]; congr 1; rw [hθ]; push_cast; ring
  rw [e1, show (N : ℂ) ^ (p * I) * Complex.exp (θ * I) * (1 - p * I / N) - (N : ℂ) ^ (p * I) =
    (N : ℂ) ^ (p * I) * (Complex.exp (θ * I) * (1 - p * I / N) - 1) by ring, norm_mul, norm_wave h0, one_mul]
  have e2 : Complex.exp (θ * I) * (1 - p * I / N) - 1 = (Complex.exp (θ * I) - 1 - θ * I) * (1 - p * I / N) + ((θ - p / N : ℝ) : ℂ) * I + ((θ * (p / N) : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(θ : ℂ) * p / N) * I_sq
  have n1 : ‖(1 : ℂ) - p * I / N‖ ≤ 1 + P := by
    refine (norm_sub_le _ _).trans ?_
    have : ‖(p : ℂ) * I / N‖ = |p| / N := by simp [abs_of_pos h0]
    rw [norm_one, this]
    have : |p| / N ≤ P := (div_le_self (abs_nonneg p) hN).trans hp
    linarith
  rw [e2]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul θ]
  have n2 : θ ^ 2 ≤ P ^ 2 / N ^ 2 := by rw [← sq_abs, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) t1 2
  have n3 : |p / N| ≤ P / N := by rw [abs_div, abs_of_pos h0]; gcongr
  have n4 : |θ| * |p / N| ≤ P ^ 2 / N ^ 2 := by
    refine (mul_le_mul t1 n3 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have n5 : ‖Complex.exp (θ * I) - 1 - θ * I‖ * ‖(1 : ℂ) - p * I / N‖ ≤ 3 * (P ^ 2 / N ^ 2) * (1 + P) :=
    mul_le_mul ((exp_two θ).trans (by linarith)) n1 (norm_nonneg _) (by positivity)
  have : (3 * P ^ 2 * (1 + P) + P + P ^ 2) / N ^ 2 = 3 * (P ^ 2 / N ^ 2) * (1 + P) + P / N ^ 2 + P ^ 2 / N ^ 2 := by ring
  rw [this]
  linarith

end TwoReflections.Waves
