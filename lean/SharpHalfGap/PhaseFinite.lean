/-
"The Sharp Five-Valent Gap at Common Spin One Half", Lemma A.2: the sums that enter the angle bound of
the first family. `T i` is the length to the right of the first `i` cells, `D i` the sum of the first `i`
differences `ρ_j - μ_j = 1/(p - j) + 1/(p + j)`.
-/
import SharpHalfGap.PhaseBarrier
import SharpHalfGap.PhaseLevels
import SharpHalfGap.PhaseSecond
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

namespace SharpHalfGap

open Finset

/-! ### Two sums of the coefficient `-log (1 - e^{-y})` -/

lemma exp_step_one {k a b : ℝ} (hk : 0 < k) :
    Real.exp (-(k * a)) / k * (a - b) ≤ Real.exp (-(k * b)) / k ^ 2 - Real.exp (-(k * a)) / k ^ 2 := by
  have h1 := Real.add_one_le_exp (k * a - k * b)
  have h2 : Real.exp (-(k * b)) = Real.exp (-(k * a)) * Real.exp (k * a - k * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(k * a))).le
  rw [← sub_div, div_mul_eq_mul_div, div_le_div_iff₀ hk (by positivity), h2]
  nlinarith

lemma exp_step_two {k a b : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hab : b ≤ a) :
    Real.exp (-(k * a)) / k * ((a ^ 2 - b ^ 2) / 2) ≤
      (1 + k * b) * Real.exp (-(k * b)) / k ^ 3 - (1 + k * a) * Real.exp (-(k * a)) / k ^ 3 := by
  have hd : 0 ≤ k * a - k * b := by nlinarith
  have h1 := Real.quadratic_le_exp_of_nonneg hd
  have h2 : Real.exp (-(k * b)) = Real.exp (-(k * a)) * Real.exp (k * a - k * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : k ^ 2 * ((a ^ 2 - b ^ 2) / 2) ≤ (1 + k * b) * Real.exp (k * a - k * b) - (1 + k * a) := by
    have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + k * b by positivity)
    nlinarith [mul_nonneg (mul_nonneg hk.le hb) (sq_nonneg (k * a - k * b))]
  have h3 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(k * a))).le
  rw [← sub_div, div_mul_eq_mul_div, div_le_div_iff₀ hk (by positivity), h2]
  have := mul_le_mul_of_nonneg_left h3 hk.le
  nlinarith

/-- `∑ b(T_i) (T_i - T_{i+1}) ≤ ζ(2)` and `∑ b(T_i) (T_i² - T_{i+1}²)/2 ≤ ζ(3)` for a decreasing
sequence that ends at `0`, with `b(y) = -log (1 - e^{-y})`. -/
lemma sum_log_le {T : ℕ → ℝ} {M : ℕ} (hT : ∀ i < M, T (i + 1) < T i) (hM : T M = 0) :
    ∑ i ∈ range M, -Real.log (1 - Real.exp (-T i)) * (T i - T (i + 1)) ≤
        ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 ∧
      ∑ i ∈ range M, -Real.log (1 - Real.exp (-T i)) * ((T i ^ 2 - T (i + 1) ^ 2) / 2) ≤
        ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 := by
  have hnn : ∀ j ≤ M, 0 ≤ T (M - j) := by
    intro j
    induction j with
    | zero => intro _; simp [hM]
    | succ j ih =>
      intro hj
      have := hT (M - (j + 1)) (by omega)
      rw [show M - (j + 1) + 1 = M - j by omega] at this
      linarith [ih (by omega)]
  have hn : ∀ i ≤ M, 0 ≤ T i := fun i hi => by
    have := hnn (M - i) (by omega); rwa [show M - (M - i) = i by omega] at this
  have hpos : ∀ i < M, 0 < T i := fun i hi => (hn (i + 1) hi).trans_lt (hT i hi)
  have hser : ∀ i < M, HasSum (fun n : ℕ => Real.exp (-(((n : ℝ) + 1) * T i)) / (n + 1))
      (-Real.log (1 - Real.exp (-T i))) := fun i hi => by
    have h1 : |Real.exp (-T i)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith [hpos i hi]
    refine (Real.hasSum_pow_div_log_of_abs_lt_one h1).congr_fun ?_
    intro n
    rw [← Real.exp_nat_mul]; push_cast; congr 2; ring
  constructor
  · refine hasSum_le (fun n => ?_) (hasSum_sum fun i hi =>
      (hser i (mem_range.1 hi)).mul_right (T i - T (i + 1))) (Summable.hasSum ?_)
    · have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine (sum_le_sum fun i _ => exp_step_one hk).trans ?_
      rw [sum_range_sub (fun i => Real.exp (-(((n : ℝ) + 1) * T i)) / ((n : ℝ) + 1) ^ 2) M, hM]
      have : 0 < Real.exp (-(((n : ℝ) + 1) * T 0)) / ((n : ℝ) + 1) ^ 2 := by positivity
      simp only [mul_zero, neg_zero, Real.exp_zero]
      linarith
    · exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  · refine hasSum_le (fun n => ?_) (hasSum_sum fun i hi =>
      (hser i (mem_range.1 hi)).mul_right ((T i ^ 2 - T (i + 1) ^ 2) / 2)) (Summable.hasSum ?_)
    · have hk : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine (sum_le_sum fun i hi => exp_step_two hk (hn (i + 1) (mem_range.1 hi))
        (hT i (mem_range.1 hi)).le).trans ?_
      rw [sum_range_sub (fun i => (1 + ((n : ℝ) + 1) * T i) * Real.exp (-(((n : ℝ) + 1) * T i)) /
        ((n : ℝ) + 1) ^ 3) M, hM]
      have h0 := hn 0 (Nat.zero_le _)
      have : 0 < (1 + ((n : ℝ) + 1) * T 0) * Real.exp (-(((n : ℝ) + 1) * T 0)) / ((n : ℝ) + 1) ^ 3 := by
        positivity
      simp only [mul_zero, neg_zero, Real.exp_zero, add_zero, mul_one]
      linarith
    · exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3))

lemma zeta_two_le : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 ≤ 1.645 := by
  have h := hasSum_zeta_two
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [range_one, sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  rw [h.tsum_eq]
  have h1 := Real.pi_lt_d6
  have h2 := Real.pi_pos
  nlinarith

lemma zeta_three_le : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 ≤ 1.2021 := by
  have key : ∀ n : ℕ, ∑ i ∈ range (n + 10), 1 / ((i : ℝ) + 1) ^ 3 ≤
      1.20208 - 1 / (2 * ((n : ℝ) + 10) * (n + 11)) := by
    intro n
    induction n with
    | zero => norm_num [sum_range_succ]
    | succ n ih =>
      rw [show n + 1 + 10 = (n + 10) + 1 by ring, sum_range_succ]
      have : 1 / (((n + 10 : ℕ) : ℝ) + 1) ^ 3 ≤ 1 / (2 * ((n : ℝ) + 10) * (n + 11)) -
          1 / (2 * (((n + 1 : ℕ) : ℝ) + 10) * ((n + 1 : ℕ) + 11)) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        nlinarith [mul_nonneg this this, pow_nonneg this 3, pow_nonneg this 4]
      linarith
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun n => ?_
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (show n ≤ n + 10 by omega))
    fun i _ _ => by positivity).trans ((key n).trans ?_)
  have : 0 < 1 / (2 * ((n : ℝ) + 10) * (n + 11)) := by positivity
  linarith

/-! ### The harmonic sum of the discretisation -/

lemma harmonic_sum_le {M : ℕ} (hM : 30 ≤ M) :
    ∑ i ∈ range M, (hn (i + 1) / ((i : ℝ) + 1) ^ 2 - 1 / (3 * ((i : ℝ) + 1) ^ 3)) ≤ 2.0061 := by
  have h0 : ∑ i ∈ range 30, (hn (i + 1) / ((i : ℝ) + 1) ^ 2 - 1 / (3 * ((i : ℝ) + 1) ^ 3)) +
      (hn 30 + 1) / 30 ≤ 2.0061 := by
    have : ∑ i ∈ range 30, ((∑ j ∈ range (i + 1), 1 / ((j : ℚ) + 1)) / ((i : ℚ) + 1) ^ 2 -
        1 / (3 * ((i : ℚ) + 1) ^ 3)) + ((∑ j ∈ range 30, 1 / ((j : ℚ) + 1)) + 1) / 30 ≤ (20061 / 10000 : ℚ) := by
      decide +kernel
    have h := (Rat.cast_le (K := ℝ)).2 this
    push_cast at h
    refine le_trans (le_of_eq ?_) (h.trans (by norm_num))
    simp only [hn]
  suffices h : ∀ n : ℕ, ∑ i ∈ range (30 + n), (hn (i + 1) / ((i : ℝ) + 1) ^ 2 -
      1 / (3 * ((i : ℝ) + 1) ^ 3)) + (hn (30 + n) + 1) / ((30 + n : ℕ) : ℝ) ≤ 2.0061 by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hM
    have h1 := h n
    have h2 : 0 ≤ (hn (30 + n) + 1) / ((30 + n : ℕ) : ℝ) := by
      have := hn_pos (show 0 < 30 + n by omega)
      positivity
    linarith
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    refine le_trans ?_ ih
    rw [show 30 + (n + 1) = 30 + n + 1 by ring, sum_range_succ, hn_succ]
    generalize hk : 30 + n = k at *
    have hk0 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    have hH := hn_pos (show 0 < k by omega)
    generalize hn k = H at *
    have e : 0 ≤ (H + 1) / (k : ℝ) - (H + 1 / ((k : ℝ) + 1) + 1) / ((k + 1 : ℕ) : ℝ) -
        (H + 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 := by
      push_cast
      rw [show (H + 1) / (k : ℝ) - (H + 1 / ((k : ℝ) + 1) + 1) / ((k : ℝ) + 1) -
        (H + 1 / ((k : ℝ) + 1)) / ((k : ℝ) + 1) ^ 2 =
          (H * (k + 1) + 1) / (k * (k + 1) ^ 3) by field_simp; ring]
      positivity
    have e2 : 0 ≤ 1 / (3 * ((k : ℝ) + 1) ^ 3) := by positivity
    linarith

end SharpHalfGap
