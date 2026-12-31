/-
"The Sharp Five-Valent Gap at Common Spin One Half", Lemma 2.1 (odd dimension). Here
`a = K + x`, `b = K + y`, `c = K + e`, `M = K + 1 + x + y + e`; the paper's `D` is `K + 1`, its `z`
is `e`, its `h` is `y + e`, and its row `j` is the row `i = j - 1`.
-/
import SharpHalfGap.Chain

namespace SharpHalfGap

open Finset VolumeGap

/-- `A_{i+1}`. -/
noncomputable def oA (K x y e i : ℕ) : ℝ :=
  ((K : ℝ) + x + y + e + 2 + i) * (1 + y + e + i) * (K + x + 1 - i) / (K + 1 - i)

/-- `C_{i+1}`. -/
noncomputable def oC (K y e i : ℕ) : ℝ :=
  ((K : ℝ) + y + e + 2 + i) * ((i + 1 + y) * (i + 1 + e)) / (i + 1)

/-- `W_{i+1}`. -/
noncomputable def oW (K x y e i : ℕ) : ℝ := (oA K x y e i + oC K y e i) / 2

variable {K x y e i : ℕ}

lemma oA_nonneg (hi : i ≤ K) : 0 ≤ oA K x y e i := by
  have h : (i : ℝ) ≤ K := by exact_mod_cast hi
  have h1 : (0 : ℝ) ≤ K + x + 1 - i := by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
  have h2 : (0 : ℝ) ≤ K + 1 - i := by linarith
  unfold oA
  exact div_nonneg (mul_nonneg (by positivity) h1) h2

lemma oC_nonneg : 0 ≤ oC K y e i := by unfold oC; positivity

/-- `A_j - C_j` in the form that shows its monotonicity. -/
lemma oA_sub_oC (hi : i ≤ K) : oA K x y e i - oC K y e i =
    x * (1 + y + e + i) * (1 + (K + x + y + e + 2 + i) / (K + 1 - i)) -
      y * e * (1 + (K + 1 + y + e) / (i + 1)) := by
  have h : (i : ℝ) ≤ K := by exact_mod_cast hi
  have h2 : (K : ℝ) + 1 - i ≠ 0 := by linarith
  unfold oA oC
  field_simp
  ring

lemma oA_sub_oC_mono (hi : i + 1 ≤ K) :
    oA K x y e i - oC K y e i ≤ oA K x y e (i + 1) - oC K y e (i + 1) := by
  rw [oA_sub_oC (by omega), oA_sub_oC hi]
  have h : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi
  push_cast
  have h1 : (0 : ℝ) < K + 1 - (i + 1) := by linarith
  have h2 : (0 : ℝ) < K + 1 - i := by linarith
  refine sub_le_sub ?_ ?_
  · refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ?_
      (by positivity) (by positivity)
    refine add_le_add le_rfl (div_le_div₀ (by positivity) (by linarith) h1 (by linarith))
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))

/-- **The bound on the mean**, `W_j > t_j (M + 1 + t_j)`. -/
lemma oW_gt (hi : i ≤ K) (hxy : x ≤ y) (hye : y ≤ e) :
    ((i : ℝ) + (1 + x + y + e) / 2) *
      ((K : ℝ) + 1 + x + y + e + 1 + (i + (1 + x + y + e) / 2)) < oW K x y e i := by
  have h : (i : ℝ) ≤ K := by exact_mod_cast hi
  have r1 : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have r2 : (y : ℝ) ≤ e := by exact_mod_cast hye
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = K + 1 - i := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = i + (1 + x + y + e) / 2 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (1 + y + e - x) / 2 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by linarith
  have ht0 : 0 < t := by rw [ht]; positivity
  have hu1 : (x + 1) / 2 ≤ u := by linarith
  have hK : (K : ℝ) = β + i - 1 := by linarith
  have key : oW K x y e i - t * ((K : ℝ) + 1 + x + y + e + 1 + t) =
      u * β + (u - x) * t + x * t * (t + u) / β +
        y * e * (K + y + e + 2 + i) / (2 * (i + 1)) := by
    unfold oW oA oC
    rw [show (K : ℝ) + 1 - i = β by linarith, hK, ht, hu]
    field_simp
    ring
  have h1 : 0 ≤ (y : ℝ) * e * (K + y + e + 2 + i) / (2 * (i + 1)) := by positivity
  have h2 : (β + t) / 2 + x / β * (β ^ 2 / 2 - t * β / 2 + t ^ 2) ≤
      u * β + (u - x) * t + x * t * (t + u) / β := by
    have e1 : x / β * (β ^ 2 / 2 - t * β / 2 + t ^ 2) = x * (β - t) / 2 + x * t ^ 2 / β := by
      field_simp
    have e2 : x * t * (t + u) / β = x * t ^ 2 / β + x * t * u / β := by ring
    have e3 : 0 ≤ x * t * u / β := by
      have : 0 ≤ u := by linarith
      positivity
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_right hu1 (add_pos hβ0 ht0).le]
  have h3 : 0 ≤ x / β * (β ^ 2 / 2 - t * β / 2 + t ^ 2) :=
    mul_nonneg (by positivity) (by nlinarith [sq_nonneg (β - t), sq_nonneg t, sq_nonneg β])
  rw [← ht]
  linarith

/-- Row `j` of the block, squared: the middle and the last terms of the proof of Lemma 2.1. -/
lemma row_ge {A C p q : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (A + C) / 2 * (p - q) ^ 2 + 1 / 2 * ((A - C) * (p ^ 2 - q ^ 2)) ≤ (√A * p - √C * q) ^ 2 := by
  have h1 := Real.sq_sqrt hA
  have h2 := Real.sq_sqrt hC
  have : (√A * p - √C * q) ^ 2 - ((A + C) / 2 * (p - q) ^ 2 +
      1 / 2 * ((A - C) * (p ^ 2 - q ^ 2))) = (√A - √C) ^ 2 * (p * q) := by
    linear_combination (p ^ 2 - p * q) * h1 + (q ^ 2 - p * q) * h2
  have h3 : 0 ≤ (√A - √C) ^ 2 * (p * q) := by positivity
  linarith

/-- Summation by parts: `∑ δ_i (w_i - w_{i+1}) ≥ -δ_n w_{n+1}` for nondecreasing `δ`, `w ≥ 0`,
`w_0 = 0`. -/
lemma abel_ge {δ w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (h0 : w 0 = 0) :
    ∀ n, (∀ i < n, δ i ≤ δ (i + 1)) →
      -(δ n * w (n + 1)) ≤ ∑ i ∈ range (n + 1), δ i * (w i - w (i + 1)) := by
  intro n
  induction n with
  | zero => intro _; simp [h0]
  | succ n ih =>
    intro hδ
    rw [sum_range_succ]
    have h1 := ih fun i hi => hδ i (by omega)
    have h2 := mul_le_mul_of_nonneg_right (hδ n (by omega)) (hw (n + 1))
    linarith

/-- The substitution `v_i = √(i (D - i)) |z_i|`. -/
noncomputable def oV (K : ℕ) (z : ℕ → ℝ) (i : ℕ) : ℝ := √((i : ℝ) * (K + 1 - i)) * |z i|

lemma oV_nonneg (z : ℕ → ℝ) : 0 ≤ oV K z i := by unfold oV; positivity

/-- **Lemma 2.1.** For the block `B` of the chain and a vector `z` on its `K` columns,
`‖B z‖² / 4 ≥ ∑_j W_j (v_{j-1} - v_j)²`; the first difference is dropped. -/
theorem odd_lemma {z : ℕ → ℝ} (hK : z (K + 1) = 0) {c : ℕ → ℝ}
    (hc0 : ∀ i ≤ K, c (2 * i) = 2 * √((i * ((1 + y + e : ℕ) + i)) *
      (((K + x : ℕ) + 1 - i) * ((K + x : ℕ) + (1 + y + e : ℕ) + 1 + i))))
    (hc1 : ∀ i ≤ K, c (2 * i + 1) = 2 * √(((((K + y : ℕ) : ℝ) + (K + e : ℕ) + 2) ^ 2 -
      ((1 + y + e : ℕ) + (2 * i + 1)) ^ 2) *
      (((1 + y + e : ℕ) + (2 * i + 1)) ^ 2 - (((K + y : ℕ) : ℝ) - (K + e : ℕ)) ^ 2) / 16)) :
    ∑ i ∈ range K, oW K x y e (i + 1) * (oV K z (i + 1) - oV K z (i + 2)) ^ 2 ≤
      1 / 4 * ∑ i ∈ range (K + 1), (c (2 * i) * z i + c (2 * i + 1) * z (i + 1)) ^ 2 := by
  have hrow : ∀ i ∈ range (K + 1), oW K x y e i * (oV K z i - oV K z (i + 1)) ^ 2 +
      1 / 2 * ((oA K x y e i - oC K y e i) * (oV K z i ^ 2 - oV K z (i + 1) ^ 2)) ≤
      1 / 4 * (c (2 * i) * z i + c (2 * i + 1) * z (i + 1)) ^ 2 := by
    intro i hi
    have hi : i ≤ K := by rw [mem_range] at hi; omega
    have h : (i : ℝ) ≤ K := by exact_mod_cast hi
    refine (row_ge (oA_nonneg hi) oC_nonneg (oV_nonneg z) (oV_nonneg z)).trans ?_
    have hP : √(oA K x y e i) * oV K z i = 1 / 2 * (c (2 * i) * |z i|) := by
      rw [hc0 i hi, oV, ← mul_assoc, ← Real.sqrt_mul (oA_nonneg hi)]
      have : oA K x y e i * (i * (K + 1 - i)) = (i * ((1 + y + e : ℕ) + i)) *
          (((K + x : ℕ) + 1 - i) * ((K + x : ℕ) + (1 + y + e : ℕ) + 1 + i)) := by
        have h2 : (K : ℝ) + 1 - i ≠ 0 := by linarith
        unfold oA
        push_cast
        field_simp
        ring
      rw [this]
      ring
    have hQ : √(oC K y e i) * oV K z (i + 1) = 1 / 2 * (c (2 * i + 1) * |z (i + 1)|) := by
      rw [hc1 i hi, oV, ← mul_assoc, ← Real.sqrt_mul oC_nonneg]
      have : oC K y e i * (((i + 1 : ℕ) : ℝ) * (K + 1 - (i + 1 : ℕ))) =
          ((((K + y : ℕ) : ℝ) + (K + e : ℕ) + 2) ^ 2 -
            ((1 + y + e : ℕ) + (2 * i + 1)) ^ 2) *
          (((1 + y + e : ℕ) + (2 * i + 1)) ^ 2 - (((K + y : ℕ) : ℝ) - (K + e : ℕ)) ^ 2) / 16 := by
        unfold oC
        push_cast
        field_simp
        ring
      rw [this]
      ring
    have c0 : 0 ≤ c (2 * i) := by rw [hc0 i hi]; positivity
    have c1 : 0 ≤ c (2 * i + 1) := by rw [hc1 i hi]; positivity
    rw [hP, hQ]
    have : -(|z i| * |z (i + 1)|) ≤ z i * z (i + 1) := by
      rw [← abs_mul]; exact neg_abs_le _
    have h3 := mul_le_mul_of_nonneg_left this (mul_nonneg c0 c1)
    have h4 := sq_abs (z i)
    have h5 := sq_abs (z (i + 1))
    have : 1 / 4 * (c (2 * i) * z i + c (2 * i + 1) * z (i + 1)) ^ 2 -
        (1 / 2 * (c (2 * i) * |z i|) - 1 / 2 * (c (2 * i + 1) * |z (i + 1)|)) ^ 2 =
        1 / 2 * (c (2 * i) * c (2 * i + 1) * (z i * z (i + 1)) -
          c (2 * i) * c (2 * i + 1) * -(|z i| * |z (i + 1)|)) := by
      linear_combination (-1 / 4 * c (2 * i) ^ 2) * h4 + (-1 / 4 * c (2 * i + 1) ^ 2) * h5
    linarith
  have hs := sum_le_sum hrow
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  have habel := abel_ge (δ := fun i => oA K x y e i - oC K y e i) (w := fun i => oV K z i ^ 2)
    (fun i => sq_nonneg _) (by simp [oV]) K fun i hi => oA_sub_oC_mono hi
  have hVK : oV K z (K + 1) = 0 := by rw [oV, hK]; simp
  simp only [hVK] at habel
  rw [sum_range_succ'] at hs
  have hfirst : 0 ≤ oW K x y e 0 * (oV K z 0 - oV K z (0 + 1)) ^ 2 :=
    mul_nonneg (div_nonneg (add_nonneg (oA_nonneg K.zero_le) oC_nonneg) (by norm_num))
      (sq_nonneg _)
  simp only [add_assoc, Nat.reduceAdd] at hs hfirst habel ⊢
  norm_num at habel hs hfirst ⊢
  linarith

end SharpHalfGap
