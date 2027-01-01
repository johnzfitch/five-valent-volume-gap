/-
The numerical constants of "What the Three Pairings Measure" and of Corollary 6.1 of "The Other Conserved Quantity".

`lg x = log x - ψ(x)` lies between `1/(2x) + 1/(12x²) - 1/(120x⁴)` and `1/(2x) + 1/(12x²)`. The values at `1, …, 19` follow from the value at `20` by the
recursion `lg x = lg (x + 1) + 1/x - log (1 + 1/x)`, and the tails of the three series are bounded by telescoping sums.
-/
import PhaseRule.PhaseDigamma

namespace PairingMeasurements.ConstNum

open Filter Topology Finset

/-- `log x - ψ(x)`. -/
noncomputable def lg (x : ℝ) : ℝ := Real.log x - logDeriv Real.Gamma x

lemma psi_succ {x : ℝ} (hx : 0 < x) : logDeriv Real.Gamma (x + 1) = logDeriv Real.Gamma x + 1 / x := by
  have h1 := PhaseRule.PhaseAux.hasDerivAt_log_Gamma hx
  have h2 := (PhaseRule.PhaseAux.hasDerivAt_log_Gamma (by linarith : 0 < x + 1)).comp_add_const x 1
  have h3 : HasDerivAt (fun y => Real.log y + (Real.log ∘ Real.Gamma) y) (x⁻¹ + logDeriv Real.Gamma x) x := (Real.hasDerivAt_log hx.ne').add h1
  have h4 : (fun y => (Real.log ∘ Real.Gamma) (y + 1)) =ᶠ[𝓝 x] fun y => Real.log y + (Real.log ∘ Real.Gamma) y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp only [Function.comp]
    rw [Real.Gamma_add_one hy.ne', Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']
  rw [h2.unique (h3.congr_of_eventuallyEq h4), one_div, add_comm]

lemma lg_succ {x : ℝ} (hx : 0 < x) : lg x = lg (x + 1) + 1 / x - Real.log ((x + 1) / x) := by
  unfold lg
  rw [psi_succ hx, Real.log_div (by linarith) hx.ne']
  ring

lemma tendsto_lg (x : ℝ) : Tendsto (fun n : ℕ => lg (x + n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h2 := (PhaseRule.PhaseAux.tendsto_psi_sub_log.comp h).neg
  rw [neg_zero] at h2
  exact h2.congr fun n => by simp [lg]

/-- Bounds for `log (1 + 1/x)`. -/
lemma log_bounds {x : ℝ} (hx : 0 < x) (n : ℕ) :
    2 * ∑ i ∈ range n, (1 / (2 * x + 1)) ^ (2 * i + 1) / (2 * i + 1) ≤ Real.log ((x + 1) / x) ∧ Real.log ((x + 1) / x) ≤
      2 * (∑ i ∈ range n, (1 / (2 * x + 1)) ^ (2 * i + 1) / (2 * i + 1) + (1 / (2 * x + 1)) ^ (2 * n + 1) / (1 - (1 / (2 * x + 1)) ^ 2)) := by
  have h0 : 0 ≤ 1 / (2 * x + 1) := by positivity
  have h1 : 1 / (2 * x + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h2 : (1 + 1 / (2 * x + 1)) / (1 - 1 / (2 * x + 1)) = (x + 1) / x := by
    have h3 : 1 - 1 / (2 * x + 1) = 2 * x / (2 * x + 1) := by field_simp; ring
    rw [h3]; field_simp; ring
  have a := Real.sum_range_le_log_div h0 h1 n
  have b := Real.log_div_le_sum_range_add h0 h1 n
  rw [h2] at a b
  constructor <;> linarith

lemma step {x : ℝ} (hx : 0 < x) (n : ℕ) :
    lg (x + 1) + 1 / x - 2 * (∑ i ∈ range n, (1 / (2 * x + 1)) ^ (2 * i + 1) / (2 * i + 1) + (1 / (2 * x + 1)) ^ (2 * n + 1) / (1 - (1 / (2 * x + 1)) ^ 2)) ≤ lg x ∧
      lg x ≤ lg (x + 1) + 1 / x - 2 * ∑ i ∈ range n, (1 / (2 * x + 1)) ^ (2 * i + 1) / (2 * i + 1) := by
  rw [lg_succ hx]
  have := log_bounds hx n
  constructor <;> linarith

/-- A sequence with limit zero whose steps go down is nonnegative. -/
lemma nonneg_of_steps {f : ℕ → ℝ} (h : ∀ n, f (n + 1) ≤ f n) (h0 : Tendsto f atTop (𝓝 0)) : 0 ≤ f 0 :=
  (antitone_nat_of_succ_le h).le_of_tendsto h0 0

lemma tendsto_shift_pow (x : ℝ) (k : ℕ) : Tendsto (fun n : ℕ => 1 / (x + (n : ℝ)) ^ (k + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  refine ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp h).inv_tendsto_atTop.congr fun n => ?_
  simp

lemma lg_le {x : ℝ} (hx : 0 < x) : lg x ≤ 1 / (2 * x) + 1 / (12 * x ^ 2) := by
  have h := nonneg_of_steps (f := fun n : ℕ => 1 / 2 * (1 / (x + n) ^ 1) + 1 / 12 * (1 / (x + n) ^ 2) - lg (x + n)) (fun n => ?_) ?_
  · simp only [Nat.cast_zero, add_zero, pow_one] at h
    have e : 1 / (2 * x) + 1 / (12 * x ^ 2) = 1 / 2 * (1 / x) + 1 / 12 * (1 / x ^ 2) := by field_simp
    linarith
  · have hy : 0 < x + (n : ℝ) := by positivity
    push_cast
    rw [← add_assoc]
    generalize x + (n : ℝ) = y at hy
    have s := (step hy 2).2
    simp only [sum_range_succ, sum_range_zero] at s
    norm_num at s
    have k : (1 / 2 * (1 / y ^ 1) + 1 / 12 * (1 / y ^ 2)) - (1 / 2 * (1 / (y + 1) ^ 1) + 1 / 12 * (1 / (y + 1) ^ 2)) - (1 / y - 2 * (1 / (2 * y + 1) + (1 / (2 * y + 1)) ^ 3 / 3)) =
        (2 * y ^ 2 + 2 * y + 1) / (12 * y ^ 2 * (y + 1) ^ 2 * (2 * y + 1) ^ 3) := by field_simp; ring
    have k2 : 0 ≤ (2 * y ^ 2 + 2 * y + 1) / (12 * y ^ 2 * (y + 1) ^ 2 * (2 * y + 1) ^ 3) := by positivity
    simp only [one_div, inv_pow] at k s ⊢
    linarith
  · simpa only [mul_zero, add_zero, sub_zero, zero_add, Nat.reduceAdd] using (((tendsto_shift_pow x 0).const_mul (1 / 2)).add ((tendsto_shift_pow x 1).const_mul (1 / 12))).sub (tendsto_lg x)

set_option maxHeartbeats 800000 in
lemma le_lg {x : ℝ} (hx : 0 < x) : 1 / (2 * x) + 1 / (12 * x ^ 2) - 1 / (120 * x ^ 4) ≤ lg x := by
  have h := nonneg_of_steps (f := fun n : ℕ => lg (x + n) - (1 / 2 * (1 / (x + n) ^ 1) + 1 / 12 * (1 / (x + n) ^ 2) - 1 / 120 * (1 / (x + n) ^ 4))) (fun n => ?_) ?_
  · simp only [Nat.cast_zero, add_zero, pow_one] at h
    have e : 1 / (2 * x) + 1 / (12 * x ^ 2) - 1 / (120 * x ^ 4) = 1 / 2 * (1 / x) + 1 / 12 * (1 / x ^ 2) - 1 / 120 * (1 / x ^ 4) := by field_simp
    linarith
  · have hy : 0 < x + (n : ℝ) := by positivity
    push_cast
    rw [← add_assoc]
    generalize x + (n : ℝ) = y at hy
    have s := (step hy 3).1
    have e : 1 - (1 / (2 * y + 1)) ^ 2 = 4 * y * (y + 1) / (2 * y + 1) ^ 2 := by field_simp; ring
    rw [e] at s
    simp only [sum_range_succ, sum_range_zero] at s
    norm_num at s
    have k : (1 / y - 2 * (1 / (2 * y + 1) + (1 / (2 * y + 1)) ^ 3 / 3 + (1 / (2 * y + 1)) ^ 5 / 5 + (1 / (2 * y + 1)) ^ 7 / (4 * y * (y + 1) / (2 * y + 1) ^ 2))) -
        ((1 / 2 * (1 / y ^ 1) + 1 / 12 * (1 / y ^ 2) - 1 / 120 * (1 / y ^ 4)) - (1 / 2 * (1 / (y + 1) ^ 1) + 1 / 12 * (1 / (y + 1) ^ 2) - 1 / 120 * (1 / (y + 1) ^ 4))) =
        (40 * y ^ 6 + 120 * y ^ 5 + 182 * y ^ 4 + 164 * y ^ 3 + 76 * y ^ 2 + 14 * y + 1) / (120 * y ^ 4 * (y + 1) ^ 4 * (2 * y + 1) ^ 5) := by field_simp; ring
    have k2 : 0 ≤ (40 * y ^ 6 + 120 * y ^ 5 + 182 * y ^ 4 + 164 * y ^ 3 + 76 * y ^ 2 + 14 * y + 1) / (120 * y ^ 4 * (y + 1) ^ 4 * (2 * y + 1) ^ 5) := by positivity
    simp only [one_div, inv_pow] at k s ⊢
    linarith
  · simpa only [mul_zero, add_zero, sub_zero, zero_add, Nat.reduceAdd] using (tendsto_lg x).sub ((((tendsto_shift_pow x 0).const_mul (1 / 2)).add ((tendsto_shift_pow x 1).const_mul (1 / 12))).sub ((tendsto_shift_pow x 3).const_mul (1 / 120)))

/-! ### The values at `20, 19, …, 1` -/

lemma L20 : (25208281 / 10 ^ 9 : ℝ) ≤ lg 20 ∧ lg 20 ≤ 25208334 / 10 ^ 9 := by
  have a := le_lg (x := 20) (by norm_num)
  have b := lg_le (x := 20) (by norm_num)
  constructor <;> norm_num at a b ⊢ <;> linarith

lemma L19 : (26546565 / 10 ^ 9 : ℝ) ≤ lg 19 ∧ lg 19 ≤ 26546619 / 10 ^ 9 := by
  have h := L20
  have s := step (x := 19) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L18 : (28034899 / 10 ^ 9 : ℝ) ≤ lg 18 ∧ lg 18 ≤ 28034954 / 10 ^ 9 := by
  have h := L19
  have s := step (x := 18) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L17 : (29700014 / 10 ^ 9 : ℝ) ≤ lg 17 ∧ lg 17 ≤ 29700070 / 10 ^ 9 := by
  have h := L18
  have s := step (x := 17) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L16 : (31575392 / 10 ^ 9 : ℝ) ≤ lg 16 ∧ lg 16 ≤ 31575449 / 10 ^ 9 := by
  have h := L17
  have s := step (x := 16) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L15 : (33703537 / 10 ^ 9 : ℝ) ≤ lg 15 ∧ lg 15 ≤ 33703595 / 10 ^ 9 := by
  have h := L16
  have s := step (x := 15) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L14 : (36139236 / 10 ^ 9 : ℝ) ≤ lg 14 ∧ lg 14 ≤ 36139295 / 10 ^ 9 := by
  have h := L15
  have s := step (x := 14) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L13 : (38954340 / 10 ^ 9 : ℝ) ≤ lg 13 ∧ lg 13 ≤ 38954400 / 10 ^ 9 := by
  have h := L14
  have s := step (x := 13) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L12 : (42244965 / 10 ^ 9 : ℝ) ≤ lg 12 ∧ lg 12 ≤ 42245026 / 10 ^ 9 := by
  have h := L13
  have s := step (x := 12) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L11 : (46142678 / 10 ^ 9 : ℝ) ≤ lg 11 ∧ lg 11 ≤ 46142740 / 10 ^ 9 := by
  have h := L12
  have s := step (x := 11) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L10 : (50832498 / 10 ^ 9 : ℝ) ≤ lg 10 ∧ lg 10 ≤ 50832561 / 10 ^ 9 := by
  have h := L11
  have s := step (x := 10) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L9 : (56583093 / 10 ^ 9 : ℝ) ≤ lg 9 ∧ lg 9 ≤ 56583157 / 10 ^ 9 := by
  have h := L10
  have s := step (x := 9) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L8 : (63800057 / 10 ^ 9 : ℝ) ≤ lg 8 ∧ lg 8 ≤ 63800122 / 10 ^ 9 := by
  have h := L9
  have s := step (x := 8) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L7 : (73125807 / 10 ^ 9 : ℝ) ≤ lg 7 ∧ lg 7 ≤ 73125873 / 10 ^ 9 := by
  have h := L8
  have s := step (x := 7) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L6 : (85641793 / 10 ^ 9 : ℝ) ≤ lg 6 ∧ lg 6 ≤ 85641860 / 10 ^ 9 := by
  have h := L7
  have s := step (x := 6) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L5 : (103320236 / 10 ^ 9 : ℝ) ≤ lg 5 ∧ lg 5 ≤ 103320304 / 10 ^ 9 := by
  have h := L6
  have s := step (x := 5) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L4 : (130176684 / 10 ^ 9 : ℝ) ≤ lg 4 ∧ lg 4 ≤ 130176753 / 10 ^ 9 := by
  have h := L5
  have s := step (x := 4) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L3 : (175827944 / 10 ^ 9 : ℝ) ≤ lg 3 ∧ lg 3 ≤ 175828014 / 10 ^ 9 := by
  have h := L4
  have s := step (x := 3) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L2 : (270362835 / 10 ^ 9 : ℝ) ≤ lg 2 ∧ lg 2 ≤ 270362906 / 10 ^ 9 := by
  have h := L3
  have s := step (x := 2) (by norm_num) 7
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

lemma L1 : (577215654 / 10 ^ 9 : ℝ) ≤ lg 1 ∧ lg 1 ≤ 577215726 / 10 ^ 9 := by
  have h := L2
  have s := step (x := 1) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h s ⊢
  constructor <;> linarith [h.1, h.2, s.1, s.2]

end PairingMeasurements.ConstNum
