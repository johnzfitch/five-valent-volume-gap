/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 4.4: the left end for `d = 2`, through the
moments of `F` against the shifted Legendre polynomials.
-/
import SharpHalfGap.PhaseConst

namespace SharpHalfGap

open Finset Filter Topology MeasureTheory

/-- The coefficient of `t^k` in the shifted Legendre polynomial `L_n`. -/
noncomputable def aL (n k : ℕ) : ℝ := ∏ j ∈ range k, -(((n : ℝ) - j) * (n + j + 1)) / ((j : ℝ) + 1) ^ 2

lemma aL_zero (n : ℕ) : aL n 0 = 1 := by simp [aL]

lemma aL_succ (n k : ℕ) : ((k : ℝ) + 1) ^ 2 * aL n (k + 1) = -(((n : ℝ) - k) * (n + k + 1)) * aL n k := by
  rw [aL, prod_range_succ, ← aL]
  have : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  field_simp

lemma aL_eq_zero {n k : ℕ} (h : n < k) : aL n k = 0 :=
  prod_eq_zero (mem_range.2 h) (by simp)

lemma aL_ratio (n k : ℕ) : ((n : ℝ) + 1 - k) * aL (n + 1) k = (n + 1 + k) * aL n k := by
  induction k with
  | zero => simp [aL_zero]
  | succ k ih =>
    have h1 := aL_succ (n + 1) k
    have h2 := aL_succ n k
    have h0 : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    refine mul_left_cancel₀ h0 ?_
    push_cast at h1 ⊢
    linear_combination ((n : ℝ) - k) * h1 - (n + k + 2) * h2 - ((n : ℝ) - k) * (n + k + 2) * ih

/-- The three-term recurrence, by coefficients. -/
lemma aL_three (m k : ℕ) : (2 * (m : ℝ) + 3) * aL (m + 1) (k + 1) - (m + 1) * aL m (k + 1) -
    (m + 2) * aL (m + 2) (k + 1) = 2 * (2 * m + 3) * aL (m + 1) k := by
  have h1 := aL_succ (m + 1) k
  have h2 := aL_succ m k
  have h3 := aL_succ (m + 2) k
  have h4 := aL_ratio m k
  have h5 := aL_ratio (m + 1) k
  have h0 : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  refine mul_left_cancel₀ h0 ?_
  push_cast at h1 h2 h3 h4 h5 ⊢
  rw [show m + 1 + 1 = m + 2 by ring] at h5
  linear_combination (2 * (m : ℝ) + 3) * h1 - ((m : ℝ) + 1) * h2 - ((m : ℝ) + 2) * h3 -
    ((m : ℝ) + 1) * (m - k) * h4 + ((m : ℝ) + 2) * (m + k + 3) * h5

/-- `L_{n+1}(1) + L_n(1) = 0`. -/
lemma sum_aL (n : ℕ) : ∑ k ∈ range (n + 2), (aL (n + 1) k + aL n k) = 0 := by
  have h : ∀ k ∈ range (n + 2), aL (n + 1) k + aL n k =
      -(2 / ((n : ℝ) + 1)) * ((((k + 1 : ℕ) : ℝ) ^ 2 / (n + 1 + (k + 1 : ℕ)) * aL (n + 1) (k + 1))) -
        -(2 / ((n : ℝ) + 1)) * ((k : ℝ) ^ 2 / (n + 1 + k) * aL (n + 1) k) := fun k _ => by
    have h1 := aL_succ (n + 1) k
    have h2 := aL_ratio n k
    have p1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have p2 : (n : ℝ) + 1 + k ≠ 0 := by positivity
    have p3 : (n : ℝ) + 1 + (k + 1) ≠ 0 := by positivity
    push_cast at h1 ⊢
    have e2 : aL n k = ((n : ℝ) + 1 - k) * aL (n + 1) k / (n + 1 + k) := by rw [h2]; field_simp
    have e1 : ((k : ℝ) + 1) ^ 2 / (n + 1 + (k + 1)) * aL (n + 1) (k + 1) =
        -((n : ℝ) + 1 - k) * aL (n + 1) k := by
      rw [div_mul_eq_mul_div, h1]; field_simp; ring
    rw [e1, e2]; field_simp; ring
  rw [sum_congr rfl h, sum_range_sub fun k : ℕ =>
    -(2 / ((n : ℝ) + 1)) * ((k : ℝ) ^ 2 / (n + 1 + k) * aL (n + 1) k), aL_eq_zero (by omega)]
  simp

/-- `∑ a(n,k)/(z + k) = (1/z) ∏ (j - z)/(j + z)`. -/
lemma sum_aL_div {z : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (aL n k : ℂ) / (z + k) = 1 / z * ∏ j ∈ range n, ((j : ℂ) + 1 - z) / (j + 1 + z) := by
  induction n with
  | zero => simp [aL_zero]
  | succ n ih =>
    have hz1 : (n : ℂ) + 1 + z ≠ 0 := by
      have := hz (n + 1); push_cast at this; rwa [add_comm] at this
    have e0 : ∑ k ∈ range (n + 1 + 1), (aL n k : ℂ) / (z + k) = ∑ k ∈ range (n + 1), (aL n k : ℂ) / (z + k) := by
      rw [sum_range_succ, aL_eq_zero (show n < n + 1 by omega)]; simp
    have key : ((n : ℂ) + 1 + z) * ∑ k ∈ range (n + 1 + 1), (aL (n + 1) k : ℂ) / (z + k) -
        ((n : ℂ) + 1 - z) * ∑ k ∈ range (n + 1 + 1), (aL n k : ℂ) / (z + k) = 0 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      have h1 : ((∑ k ∈ range (n + 2), (aL (n + 1) k + aL n k) : ℝ) : ℂ) = 0 := by rw [sum_aL]; simp
      rw [← h1, Complex.ofReal_sum]
      refine sum_congr rfl fun k _ => ?_
      have h2 : ((n : ℂ) + 1 - k) * aL (n + 1) k = (n + 1 + k) * aL n k := by exact_mod_cast aL_ratio n k
      have := hz k
      push_cast
      field_simp
      linear_combination h2
    rw [prod_range_succ, ← mul_assoc, ← ih, ← e0, mul_div_assoc', eq_div_iff hz1]
    linear_combination key

/-! ### The norm -/

/-- `L_n(t)`. -/
noncomputable def lL (n : ℕ) (t : ℝ) : ℝ := ∑ k ∈ range (n + 1), aL n k * t ^ k

lemma lL_continuous (n : ℕ) : Continuous (lL n) := by unfold lL; fun_prop

lemma int_pow_lL (n m : ℕ) : ∫ t in (0 : ℝ)..1, t ^ m * lL n t = ∑ k ∈ range (n + 1), aL n k / (m + 1 + k) := by
  have e : ∀ t : ℝ, t ^ m * lL n t = ∑ k ∈ range (n + 1), aL n k * t ^ (m + k) := fun t => by
    rw [lL, mul_sum]; exact sum_congr rfl fun k _ => by rw [pow_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun k _ => by
    exact ((continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)]
  refine sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp; rw [div_eq_mul_inv]; congr 2; ring

lemma int_pow_lL' (n m : ℕ) : ∫ t in (0 : ℝ)..1, t ^ m * lL n t =
    1 / (m + 1) * ∏ j ∈ range n, ((j : ℝ) - m) / (j + m + 2) := by
  rw [int_pow_lL]
  have h := sum_aL_div (z := m + 1) (fun k h0 => by
    have : ((m + 1 + k : ℕ) : ℂ) = 0 := by push_cast; exact h0
    exact absurd (Nat.cast_eq_zero.1 this) (by omega)) n
  have e : ∏ j ∈ range n, ((j : ℂ) + 1 - (m + 1)) / (j + 1 + (m + 1)) =
      ∏ j ∈ range n, ((j : ℂ) - m) / (j + m + 2) :=
    prod_congr rfl fun j _ => by congr 1 <;> ring
  rw [e] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

/-- `∫ L_n² = 1/(2n+1)`. -/
lemma int_lL_sq (n : ℕ) : ∫ t in (0 : ℝ)..1, lL n t ^ 2 = 1 / (2 * n + 1) := by
  have e : ∀ t : ℝ, lL n t ^ 2 = ∑ k ∈ range (n + 1), aL n k * (t ^ k * lL n t) := fun t => by
    rw [sq]; conv_lhs => rw [lL, sum_mul]
    exact sum_congr rfl fun k _ => by rw [lL]; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun k _ => by
    exact ((continuous_const.mul ((continuous_pow _).mul (lL_continuous n))).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, int_pow_lL']
  rw [sum_range_succ, sum_eq_zero fun k hk => by
    rw [prod_eq_zero hk (by simp)]; ring, zero_add]
  have h1 : (∏ j ∈ range n, ((n : ℝ) - j) / (j + 1)) = 1 := by
    rw [prod_div_distrib, div_eq_one_iff_eq (prod_ne_zero_iff.2 fun j _ => by positivity),
      ← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : ∀ m : ℕ, ∏ j ∈ range m, ((n : ℝ) + j + 1) / (n + j + 2) = (n + 1) / (n + m + 1) := fun m => by
    induction m with
    | zero => simp; field_simp
    | succ m ih => rw [prod_range_succ, ih]; push_cast; field_simp; ring
  have e3 : aL n n * (1 / ((n : ℝ) + 1) * ∏ j ∈ range n, ((j : ℝ) - n) / (j + n + 2)) =
      1 / (n + 1) * ((∏ j ∈ range n, ((n : ℝ) - j) / (j + 1)) ^ 2 *
        ∏ j ∈ range n, ((n : ℝ) + j + 1) / (n + j + 2)) := by
    rw [mul_left_comm, aL, ← prod_mul_distrib, ← prod_pow, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    have : (j : ℝ) + n + 2 ≠ 0 := by positivity
    have : (n : ℝ) + j + 2 ≠ 0 := by positivity
    field_simp; ring
  rw [e3, h1, h2]
  have : (n : ℝ) + n + 1 ≠ 0 := by positivity
  have : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-! ### The sequence -/

/-- `W_n = ∫ (1 - L_n) F dt/t`, as a finite sum of moments. -/
noncomputable def wW (r : ℝ) (n : ℕ) : ℝ := -∑ k ∈ range n, aL n (k + 1) * mm r k

lemma wW_eq (r : ℝ) {n N : ℕ} (h : n ≤ N) : wW r n = -∑ k ∈ range N, aL n (k + 1) * mm r k := by
  rw [wW, sum_subset (range_subset_range.2 h) fun k _ hk => by
    rw [aL_eq_zero (by simp at hk; omega), zero_mul]]

variable {r K : ℝ} {C : ℂ}

lemma wW_moment (h : RightData r K C) (n : ℕ) :
    r ^ 2 * wW r n = -(n * (n + 1) * ∑ k ∈ range (n + 1), aL n k * mm r k) := by
  have e1 : ∀ k, r ^ 2 * (aL n (k + 1) * mm r k) = ((n : ℝ) * (n + 1)) * (aL n k * mm r k) +
      (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) + 1) * (aL n (k + 1) * mm r (k + 1)) -
        (k : ℝ) * (k + 1) * (aL n k * mm r k)) := fun k => by
    have h1 := mm_rec h k
    have h2 := aL_succ n k
    push_cast
    linear_combination -aL n (k + 1) * h1 - mm r k * h2
  rw [wW_eq r (show n ≤ n + 1 by omega), mul_neg, mul_sum, sum_congr rfl fun k _ => e1 k,
    sum_add_distrib, sum_range_sub (fun k : ℕ => (k : ℝ) * (k + 1) * (aL n k * mm r k)),
    aL_eq_zero (show n < n + 1 by omega), ← mul_sum]
  simp

lemma wW_rec (h : RightData r K C) (m : ℕ) :
    ((m : ℝ) + 1) * (wW r (m + 1) - wW r m) - (m + 2) * (wW r (m + 2) - wW r (m + 1)) =
      2 * (2 * m + 3) * r ^ 2 / ((m + 1) * (m + 2)) * wW r (m + 1) := by
  have h1 := wW_moment h (m + 1)
  have e : ((m : ℝ) + 1) * (wW r (m + 1) - wW r m) - (m + 2) * (wW r (m + 2) - wW r (m + 1)) =
      -(2 * (2 * m + 3) * ∑ k ∈ range (m + 1 + 1), aL (m + 1) k * mm r k) := by
    rw [wW_eq r (show m + 1 ≤ m + 1 + 1 by omega), wW_eq r (show m ≤ m + 1 + 1 by omega),
      wW_eq r (show m + 2 ≤ m + 1 + 1 by omega)]
    have : ∑ k ∈ range (m + 1 + 1), 2 * (2 * (m : ℝ) + 3) * (aL (m + 1) k * mm r k) =
        ∑ k ∈ range (m + 1 + 1), ((2 * (m : ℝ) + 3) * (aL (m + 1) (k + 1) * mm r k) -
          (m + 1) * (aL m (k + 1) * mm r k) - (m + 2) * (aL (m + 2) (k + 1) * mm r k)) :=
      sum_congr rfl fun k _ => by linear_combination -mm r k * aL_three m k
    rw [mul_sum, this, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    ring
  rw [e, div_mul_eq_mul_div, eq_div_iff (by positivity)]
  push_cast at h1
  linear_combination -(2 * (2 * (m : ℝ) + 3)) * h1

/-- **`Y_n` is a positive multiple of `W_n`** for `d = 2`, `ω = 2 r`. -/
theorem wW_eq_sY (h : RightData r K C) (hr : 0 < r) : ∃ l : ℝ, 0 < l ∧
    ∀ n, wW r n = l * sY rI (mI 2) (2 * r) n := by
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, z = fun n : ℕ => ((n : ℝ) + 1) * (wW r (n + 1) - wW r n) / (2 * r) := ⟨_, rfl⟩
  have w0 : wW r 0 = 0 := by simp [wW]
  have w1 : wW r 1 = 2 * mm r 0 := by simp [wW, aL]; norm_num
  refine ⟨z 0, ?_, fun n => (eq_smul_shoot (Z := z) (Y := wW r) (ρ := rI) (μ := mI 2) (w := 2 * r)
    (M := n) w0 (fun i _ => ?_) (fun i _ => ?_) n le_rfl).2⟩
  · have := mm_pos h 0
    rw [hz]; simp only [w0, zero_add, w1, sub_zero]; push_cast; positivity
  · rw [hz, rI]; dsimp only; field_simp; ring
  · have h1 := wW_rec h i
    rw [hz, mI, ite_eq_right (by norm_num)]
    dsimp only
    push_cast
    rw [show i + 1 + 1 = i + 2 by ring, show (i : ℝ) + 1 + 1 = i + 2 by ring]
    field_simp
    field_simp at h1
    linear_combination -h1

end SharpHalfGap
