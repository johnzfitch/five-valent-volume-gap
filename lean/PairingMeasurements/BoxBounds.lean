/-
Uniform bounds: the squares of the ground state are comparable with `1 / (1 + i)`, and the weights and the factors `R` of the kernel with powers. The constants depend only on
`α`, `β` and `C - A`.
-/
import PairingMeasurements.BoxForm

namespace PairingMeasurements.Box

open Finset Radial

lemma log_step {u h : ℝ} (hu : 0 < u) (hh : 0 < u + h) : |Real.log (u + h) - Real.log u - h / u| ≤ h ^ 2 / (u * (u + h)) := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (u + h) / u by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < u / (u + h) by positivity)
  rw [Real.log_div hh.ne' hu.ne'] at h1
  rw [Real.log_div hu.ne' hh.ne'] at h2
  have e1 : (u + h) / u - 1 = h / u := by field_simp; ring
  have e2 : u / (u + h) - 1 = -(h / u) + h ^ 2 / (u * (u + h)) := by field_simp; ring
  have h3 : 0 ≤ h ^ 2 / (u * (u + h)) := by positivity
  rw [abs_le]; constructor <;> linarith

/-- The logarithm of a shifted label. -/
lemma log_shift {al x : ℝ} (hal : 0 ≤ al) {j : ℕ} (h : ((j : ℝ) + 1) / 2 ≤ al + 1 + j + x) :
    |Real.log (al + 1 + j + x) - Real.log (al + 1 + j) - x / (j + 1)| ≤ (2 * x ^ 2 + |x| * al) / (j + 1) ^ 2 := by
  have hj : (0 : ℝ) < j + 1 := by positivity
  have hu : (j : ℝ) + 1 ≤ al + 1 + j := by linarith
  have hu0 : 0 < al + 1 + j := by linarith
  have h1 := log_step hu0 (h := x) (by linarith)
  have h2 : x ^ 2 / ((al + 1 + j) * (al + 1 + j + x)) ≤ 2 * x ^ 2 / (j + 1) ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos hu0 (by linarith)) (by positivity)]
    have : ((j : ℝ) + 1) * ((j + 1) / 2) ≤ (al + 1 + j) * (al + 1 + j + x) := mul_le_mul hu h (by positivity) hu0.le
    nlinarith [sq_nonneg x]
  have h3 : |x / (al + 1 + j) - x / (j + 1)| ≤ |x| * al / (j + 1) ^ 2 := by
    have e : x / (al + 1 + j) - x / (j + 1) = -(x * al / ((al + 1 + j) * (j + 1))) := by field_simp; ring
    rw [e, abs_neg, abs_div, abs_mul, abs_of_nonneg hal, abs_of_pos (by positivity : 0 < (al + 1 + j) * ((j : ℝ) + 1))]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have h4 : (2 * x ^ 2 + |x| * al) / ((j : ℝ) + 1) ^ 2 = 2 * x ^ 2 / (j + 1) ^ 2 + |x| * al / (j + 1) ^ 2 := by ring
  rw [h4]
  calc _ = |(Real.log (al + 1 + j + x) - Real.log (al + 1 + j) - x / (al + 1 + j)) + (x / (al + 1 + j) - x / (j + 1))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (h1.trans h2) h3)

lemma harmonic_log (i : ℕ) : |∑ j ∈ range i, 1 / ((j : ℝ) + 1) - Real.log (1 + i)| ≤ 1 := by
  have h : ∀ i : ℕ, 0 ≤ ∑ j ∈ range i, 1 / ((j : ℝ) + 1) - Real.log (1 + i) ∧ ∑ j ∈ range i, 1 / ((j : ℝ) + 1) - Real.log (1 + i) ≤ 1 - 1 / (1 + (i : ℝ)) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi : (0 : ℝ) < 1 + i := by positivity
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + (i + 1 : ℕ) : ℝ) / (1 + i) by positivity)
      have h2 := Real.log_le_sub_one_of_pos (show 0 < (1 + i : ℝ) / (1 + (i + 1 : ℕ)) by positivity)
      rw [Real.log_div (by positivity) hi.ne'] at h1
      rw [Real.log_div hi.ne' (by positivity)] at h2
      have e1 : (1 + (i + 1 : ℕ) : ℝ) / (1 + i) - 1 = 1 / (1 + i) := by push_cast; field_simp; ring_nf
      have e2 : (1 + i : ℝ) / (1 + (i + 1 : ℕ)) - 1 = -(1 / (1 + (i + 1 : ℕ))) := by push_cast; field_simp; ring
      rw [sum_range_succ, show (i : ℝ) + 1 = 1 + i by ring]
      constructor <;> linarith [ih.1, ih.2]
  have := h i
  rw [abs_le]; constructor <;> linarith [this.1, this.2, (by positivity : (0 : ℝ) ≤ 1 / (1 + (i : ℝ)))]

lemma sum_sq (i : ℕ) : ∑ j ∈ range i, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∀ i : ℕ, ∑ j ∈ range (i + 1), 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((i : ℝ) + 1) := fun i => by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [sum_range_succ]
      have h1 : 1 / (((i + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / (((i : ℝ) + 1) * (i + 2)) := one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith [i.cast_nonneg (α := ℝ)])
      have h2 : 1 / (((i : ℝ) + 1) * (i + 2)) = 1 / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1) := by push_cast; field_simp; ring
      linarith
  rcases i with - | i
  · simp
  · linarith [h i, (by positivity : (0 : ℝ) ≤ 1 / ((i : ℝ) + 1))]

/-- A sequence whose logarithm has the increments `θ / (j + 1) + O(1 / (j + 1)²)`. -/
lemma pow_bounds {X : ℕ → ℝ} {θ K : ℝ} {n : ℕ} (hK : 0 ≤ K) (h : ∀ j, j < n → |Real.log (X (j + 1)) - Real.log (X j) - θ / (j + 1)| ≤ K / (j + 1) ^ 2) :
    |Real.log (X n) - Real.log (X 0) - θ * Real.log (1 + n)| ≤ 2 * K + |θ| := by
  have h1 : Real.log (X n) - Real.log (X 0) - θ * Real.log (1 + n) =
      ∑ j ∈ range n, (Real.log (X (j + 1)) - Real.log (X j) - θ / (j + 1)) + θ * (∑ j ∈ range n, 1 / ((j : ℝ) + 1) - Real.log (1 + n)) := by
    rw [sum_sub_distrib, sum_range_sub (fun j => Real.log (X j)), mul_sub, mul_sum]; simp only [mul_one_div]; ring
  rw [h1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ ∑ j ∈ range n, |Real.log (X (j + 1)) - Real.log (X j) - θ / (j + 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range n, K * (1 / ((j : ℝ) + 1) ^ 2) := sum_le_sum fun j hj => (h j (mem_range.1 hj)).trans (by rw [mul_one_div])
      _ ≤ 2 * K := by rw [← mul_sum]; nlinarith [sum_sq n]
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (harmonic_log n)

end PairingMeasurements.Box
