/-
The size `exp(-n ln n + O(n))` of the factorial bound of Theorem 8.1 (ii).
-/
import Mathlib

namespace VolumeGap

lemma six_log_factorial_lower (m : ℕ) (hm : 1 ≤ m) :
    m * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp m := Real.pow_div_factorial_le_exp _ hm0.le _
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
  linarith

lemma six_log_factorial_upper (m : ℕ) :
    Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 := Real.log_le_log hf h1
  rwa [Real.log_pow] at h2

theorem six_size : ∃ K : ℝ, ∀ n : ℕ, 7 ≤ n →
    |Real.log (22700 * (((n : ℝ) + 1) * √(2 * n) / 4 + √n / 4) * √12 *
        (((n : ℝ) + 2) ^ (((n : ℝ) - 3) / 2) / ((n - 2).factorial : ℝ) ^ ((3 : ℝ) / 2))) +
      n * Real.log n| ≤ K * n := by
  refine ⟨22800, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 5 ≤ m := by omega
  rw [show m + 2 - 2 = m by omega]
  have hN : (7 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hn
  have hMN : (m : ℝ) = ((m + 2 : ℕ) : ℝ) - 2 := by push_cast; ring
  have f1 := six_log_factorial_lower m (by omega)
  have f2 := six_log_factorial_upper m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  set F : ℝ := (m.factorial : ℝ)
  set N : ℝ := ((m + 2 : ℕ) : ℝ)
  rw [hMN] at f1 f2
  have hN0 : 0 < N := by linarith
  set C : ℝ := (N + 1) * √(2 * N) / 4 + √N / 4 with hC
  have s1 : √(2 * N) ≤ N := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have s2 : √N ≤ N := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have s3 : 1 ≤ √(2 * N) := Real.one_le_sqrt.2 (by linarith)
  have s4 : 0 ≤ √N := Real.sqrt_nonneg _
  have c1 : 1 ≤ C := by rw [hC]; nlinarith
  have c2 : C ≤ N ^ 2 := by rw [hC]; nlinarith
  have t1 : 1 ≤ √(12 : ℝ) := Real.one_le_sqrt.2 (by norm_num)
  have t2 : √(12 : ℝ) ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have e : Real.log (22700 * C * √12 * ((N + 2) ^ ((N - 3) / 2) / F ^ ((3 : ℝ) / 2))) =
      Real.log 22700 + Real.log C + Real.log √12 + ((N - 3) / 2 * Real.log (N + 2) - 3 / 2 * Real.log F) := by
    have p1 : 0 < (N + 2) ^ ((N - 3) / 2) := Real.rpow_pos_of_pos (by linarith) _
    have p2 : 0 < F ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hf _
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_div p1.ne' p2.ne', Real.log_rpow (by linarith),
      Real.log_rpow hf]
  rw [e]
  have l1 : 0 ≤ Real.log 22700 := Real.log_nonneg (by norm_num)
  have l2 : Real.log 22700 ≤ 22700 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have l3 : 0 ≤ Real.log C := Real.log_nonneg c1
  have l4 : Real.log C ≤ 2 * Real.log N := by
    have := Real.log_le_log (by linarith) c2
    rwa [Real.log_pow] at this
  have l5 : 0 ≤ Real.log √12 := Real.log_nonneg t1
  have l6 : Real.log √12 ≤ 4 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have l7 : Real.log N ≤ N := (Real.log_le_sub_one_of_pos hN0).trans (by linarith)
  have l8 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  -- the logarithm of `N + 2`
  have l9 : Real.log N ≤ Real.log (N + 2) := Real.log_le_log hN0 (by linarith)
  have l10 : N * (Real.log (N + 2) - Real.log N) ≤ 2 := by
    rw [← Real.log_div (by linarith) hN0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < (N + 2) / N by positivity)
    calc N * Real.log ((N + 2) / N) ≤ N * ((N + 2) / N - 1) := by gcongr
      _ = 2 := by field_simp; ring
  -- the logarithm of `N - 2`
  have l11 : Real.log (N - 2) ≤ Real.log N := Real.log_le_log (by linarith) (by linarith)
  have l12 : (N - 2) * (Real.log N - Real.log (N - 2)) ≤ 2 := by
    have h2 : 0 < N - 2 := by linarith
    rw [← Real.log_div hN0.ne' h2.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < N / (N - 2) by positivity)
    calc (N - 2) * Real.log (N / (N - 2)) ≤ (N - 2) * (N / (N - 2) - 1) := by gcongr
      _ = 2 := by field_simp; ring
  have g1 : (N - 3) / 2 * Real.log (N + 2) ≤ N / 2 * Real.log N + 1 := by nlinarith
  have g2 : (N - 3) / 2 * Real.log N ≤ (N - 3) / 2 * Real.log (N + 2) := by
    apply mul_le_mul_of_nonneg_left l9; linarith
  have g3 : (N - 2) * Real.log (N - 2) ≤ (N - 2) * Real.log N := by
    apply mul_le_mul_of_nonneg_left l11; linarith
  rw [abs_le]
  constructor <;> nlinarith

end VolumeGap
