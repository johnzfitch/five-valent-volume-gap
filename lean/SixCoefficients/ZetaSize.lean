/-
The size of Apéry's linear forms: `b n / a n` increases to `ζ(3)`, `0 < a n * ζ(3) - b n ≤ 6 / a n`, and `a n` grows at least like `32 ^ n`.
-/
import Mathlib
import SixCoefficients.ZetaRec

namespace SixCoefficients.Zeta

open Finset Filter Topology

theorem t_mono (n k : ℕ) : t n k ≤ t (n + 1) k := by
  unfold t
  have h1 : n.choose k ≤ (n + 1).choose k := Nat.choose_le_choose k (by omega)
  have h2 : (n + k).choose k ≤ (n + 1 + k).choose k := Nat.choose_le_choose k (by omega)
  gcongr

theorem t_nonneg (n k : ℕ) : 0 ≤ t n k := by unfold t; positivity

theorem a_pos (n : ℕ) : 0 < a n :=
  Finset.sum_pos (fun k hk => pow_pos (t_pos (by rw [Finset.mem_range] at hk; omega)) 2) ⟨0, by simp⟩

theorem a_mono (n : ℕ) : a n ≤ a (n + 1) := by
  unfold a
  calc _ ≤ ∑ k ∈ range (n + 1), t (n + 1) k ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (t_nonneg n k) (t_mono n k) 2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => sq_nonneg _

/-- The growth of `a`. -/
theorem a_growth (n : ℕ) : (32 : ℝ) ^ n ≤ a (n + 47) := by
  induction n with
  | zero =>
    have h1 : (1 : ℝ) ≤ a 0 := by simp [a, t_zero]
    have h2 : a 0 ≤ a (0 + 47) := monotone_nat_of_le_succ a_mono (by omega)
    simpa using h1.trans h2
  | succ n ih =>
    have h := rec_a (n + 46)
    have hm := a_mono (n + 46)
    have hp := a_pos (n + 46 + 1)
    unfold P at h
    push_cast at h
    rw [show n + 1 + 47 = n + 46 + 2 by omega, pow_succ]
    rw [show n + 47 = n + 46 + 1 by omega] at ih
    set x := a (n + 46 + 1)
    set y := a (n + 46 + 2)
    set z := a (n + 46)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h3 : ((n : ℝ) + 46 + 1) ^ 3 * z ≤ ((n : ℝ) + 46 + 1) ^ 3 * x := by gcongr
    have h4 : 0 ≤ (((n : ℝ) + 46 + 1) ^ 3 - 45 * ((n : ℝ) + 46 + 1) ^ 2 - 69 * ((n : ℝ) + 46 + 1) - 27) * x := by
      apply mul_nonneg _ hp.le
      ring_nf; positivity
    have h5 : ((n : ℝ) + 46 + 2) ^ 3 * (32 * x) ≤ ((n : ℝ) + 46 + 2) ^ 3 * y := by nlinarith
    have h6 : 32 * x ≤ y := le_of_mul_le_mul_left h5 (by positivity)
    linarith

/-- The determinant of the two sequences. -/
theorem casoratian (n : ℕ) : b (n + 1) * a n - a (n + 1) * b n = 6 / ((n : ℝ) + 1) ^ 3 := by
  induction n with
  | zero =>
    simp [a, b, c, t, Finset.sum_range_succ]; norm_num
  | succ n ih =>
    have h1 := rec_a n
    have h2 := rec_b n
    rw [show n + 1 + 1 = n + 2 by omega]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    rw [eq_div_iff (by positivity)] at ih ⊢
    linear_combination a (n + 1) * h2 - b (n + 1) * h1 + ih

noncomputable def r (n : ℕ) : ℝ := b n / a n

theorem r_step (n : ℕ) : r (n + 1) - r n = 6 / (((n : ℝ) + 1) ^ 3 * a n * a (n + 1)) := by
  have h := casoratian n
  have h1 := a_pos n
  have h2 := a_pos (n + 1)
  rw [eq_div_iff (by positivity)] at h
  unfold r
  field_simp
  linear_combination h

theorem r_strictMono : StrictMono r := strictMono_nat_of_lt_succ fun n => by
  have h := r_step n
  have : 0 < 6 / (((n : ℝ) + 1) ^ 3 * a n * a (n + 1)) := by have := a_pos n; have := a_pos (n + 1); positivity
  linarith

/-- An upper sequence with the same limit. -/
theorem r_upper (n N : ℕ) (h : n + 1 ≤ N) : r N + 6 / (N * a (n + 1) ^ 2) ≤ r (n + 1) + 6 / a (n + 1) ^ 2 := by
  have h0 := a_pos (n + 1)
  induction N, h using Nat.le_induction with
  | base =>
    have : 6 / (((n + 1 : ℕ) : ℝ) * a (n + 1) ^ 2) ≤ 6 / a (n + 1) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      apply le_mul_of_one_le_left (by positivity)
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  | succ N hN ih =>
    refine le_trans ?_ ih
    have hs := r_step N
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have m1 : a (n + 1) ≤ a N := monotone_nat_of_le_succ a_mono hN
    have m2 : a (n + 1) ≤ a (N + 1) := monotone_nat_of_le_succ a_mono (by omega)
    have h1 : 6 / (((N : ℝ) + 1) ^ 3 * a N * a (N + 1)) ≤ 6 / (((N : ℝ) + 1) * N * (a (n + 1) * a (n + 1))) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : ((N : ℝ) + 1) * N ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg (N : ℝ)]
      have hq : a (n + 1) * a (n + 1) ≤ a N * a (N + 1) := mul_le_mul m1 m2 h0.le (h0.le.trans m1)
      calc _ ≤ ((N : ℝ) + 1) ^ 3 * (a N * a (N + 1)) := mul_le_mul this hq (by positivity) (by positivity)
        _ = _ := by ring
    have h2 : 6 / (((N : ℝ) + 1) * N * (a (n + 1) * a (n + 1))) + 6 / (((N + 1 : ℕ) : ℝ) * a (n + 1) ^ 2) = 6 / (N * a (n + 1) ^ 2) := by
      push_cast; field_simp; ring
    linarith

theorem sum_cube_le (k : ℕ) : ∑ m ∈ range k, 1 / ((m : ℝ) + 1) ^ 3 ≤ 2 - 2 / ((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have : 1 / ((k : ℝ) + 1) ^ 3 ≤ 2 / ((k : ℝ) + 1) - 2 / ((k : ℝ) + 1 + 1) := by
      rw [show 2 / ((k : ℝ) + 1) - 2 / ((k : ℝ) + 1 + 1) = 2 / (((k : ℝ) + 1) * (k + 1 + 1)) by field_simp; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [mul_nonneg hk hk, mul_nonneg hk (mul_nonneg hk hk)]
    push_cast
    linarith

theorem t_large {n k : ℕ} (h1 : 1 ≤ k) (h : k ≤ n) : (n : ℝ) + 1 ≤ t n k := by
  have e1 : 1 ≤ n.choose k := Nat.choose_pos h
  have e2 : n + 1 ≤ (n + k).choose k := by
    calc n + 1 = (n + 1).choose 1 := by simp
      _ ≤ (n + k).choose n := by
          rw [← Nat.choose_symm_add (a := n) (b := 1)]
          exact Nat.choose_le_choose n (by omega)
      _ = _ := Nat.choose_symm_add
  unfold t
  have e3 : ((n + 1 : ℕ) : ℝ) ≤ ((n + k).choose k : ℝ) := by exact_mod_cast e2
  have e4 : (1 : ℝ) ≤ n.choose k := by exact_mod_cast e1
  push_cast at e3
  nlinarith

theorem c_near {n k : ℕ} (h : k ≤ n) : |c n k - ∑ m ∈ range n, 1 / ((m : ℝ) + 1) ^ 3| ≤ 1 / ((n : ℝ) + 1) := by
  unfold c
  rw [add_sub_cancel_left]
  calc _ ≤ ∑ m ∈ range k, |(-1) ^ m / (2 * ((m : ℝ) + 1) ^ 3 * t n (m + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ range k, 1 / (2 * ((n : ℝ) + 1)) * (1 / ((m : ℝ) + 1) ^ 3) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_range] at hm
        have hl := t_large (show 1 ≤ m + 1 by omega) (show m + 1 ≤ n by omega)
        have hp := t_pos (show m + 1 ≤ n by omega)
        rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity), ← one_div_mul_one_div_rev, one_div_mul_one_div_rev,
          one_div_mul_one_div_rev]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        calc _ = 2 * ((m : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) := by ring
          _ ≤ _ := by gcongr
    _ = 1 / (2 * ((n : ℝ) + 1)) * ∑ m ∈ range k, 1 / ((m : ℝ) + 1) ^ 3 := by rw [Finset.mul_sum]
    _ ≤ 1 / (2 * ((n : ℝ) + 1)) * 2 := by
        have := sum_cube_le k
        have : 0 < 2 / ((k : ℝ) + 1) := by positivity
        gcongr; linarith
    _ = _ := by field_simp

theorem r_near (n : ℕ) : |r n - ∑ m ∈ range n, 1 / ((m : ℝ) + 1) ^ 3| ≤ 1 / ((n : ℝ) + 1) := by
  have h0 := a_pos n
  set H := ∑ m ∈ range n, 1 / ((m : ℝ) + 1) ^ 3
  have e : r n - H = (∑ k ∈ range (n + 1), t n k ^ 2 * (c n k - H)) / a n := by
    unfold r
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show ∑ k ∈ range (n + 1), t n k ^ 2 * c n k = b n from rfl, show ∑ k ∈ range (n + 1), t n k ^ 2 = a n from rfl]
    field_simp
  rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  calc _ ≤ ∑ k ∈ range (n + 1), |t n k ^ 2 * (c n k - H)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (n + 1), 1 / ((n : ℝ) + 1) * t n k ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
        gcongr
        exact c_near (by omega)
    _ = _ := by rw [← Finset.mul_sum]; rfl

theorem r_tendsto : Tendsto r atTop (𝓝 (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3)) := by
  have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < 3 by norm_num))
    simpa using this
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => r n - ∑ m ∈ range n, 1 / ((m : ℝ) + 1) ^ 3) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact r_near n) tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using h2.add h1

/-- **The linear forms are positive and small.** -/
theorem form_bounds (n : ℕ) :
    0 < a (n + 1) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) - b (n + 1) ∧
      a (n + 1) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) - b (n + 1) ≤ 6 / a (n + 1) := by
  have h0 := a_pos (n + 1)
  set z := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3
  have h1 : r (n + 1) < z := (r_strictMono (Nat.lt_succ_self _)).trans_le (r_strictMono.monotone.ge_of_tendsto r_tendsto _)
  have h2 : z ≤ r (n + 1) + 6 / a (n + 1) ^ 2 := by
    refine le_of_tendsto r_tendsto (eventually_atTop.2 ⟨n + 1, fun N hN => ?_⟩)
    have := r_upper n N hN
    have h3 : 0 ≤ 6 / ((N : ℝ) * a (n + 1) ^ 2) := by positivity
    linarith
  have e : a (n + 1) * z - b (n + 1) = a (n + 1) * (z - r (n + 1)) := by unfold r; field_simp
  rw [e]
  refine ⟨mul_pos h0 (by linarith), ?_⟩
  calc _ ≤ a (n + 1) * (6 / a (n + 1) ^ 2) := by gcongr; linarith
    _ = _ := by field_simp

end SixCoefficients.Zeta
