/-
Apéry's two sequences `a n = ∑ t(n,k)^2` and `b n = ∑ t(n,k)^2 c(n,k)`, with `t(n,k) = C(n,k) C(n+k,k)`, and the proof that both satisfy
`(n+2)^3 u(n+2) - (34(n+1)^3 + 51(n+1)^2 + 27(n+1) + 5) u(n+1) + (n+1)^3 u(n) = 0`. The proof is the telescoping of Zagier and Cohen:
the partial sums over `k ≤ K` have a closed form, which vanishes at the end.
-/
import Mathlib

namespace SixCoefficients.Zeta

open Finset

/-- `C(n,k) C(n+k,k)`. -/
noncomputable def t (n k : ℕ) : ℝ := (n.choose k : ℝ) * ((n + k).choose k : ℝ)

/-- Apéry's double sequence with limit `ζ(3)`. -/
noncomputable def c (n k : ℕ) : ℝ :=
  ∑ m ∈ range n, 1 / ((m : ℝ) + 1) ^ 3 + ∑ m ∈ range k, (-1) ^ m / (2 * ((m : ℝ) + 1) ^ 3 * t n (m + 1))

noncomputable def a (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), t n k ^ 2

noncomputable def b (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), t n k ^ 2 * c n k

/-- The middle coefficient of the recurrence, at `n + 1`. -/
noncomputable def P (n : ℕ) : ℝ := 34 * ((n : ℝ) + 1) ^ 3 + 51 * ((n : ℝ) + 1) ^ 2 + 27 * ((n : ℝ) + 1) + 5

theorem t_zero (n : ℕ) : t n 0 = 1 := by simp [t]

theorem t_eq_zero {n k : ℕ} (h : n < k) : t n k = 0 := by simp [t, Nat.choose_eq_zero_of_lt h]

theorem t_pos {n k : ℕ} (h : k ≤ n) : 0 < t n k := by
  have h1 := Nat.choose_pos h
  have h2 := Nat.choose_pos (Nat.le_add_left k n)
  unfold t; positivity

theorem t_succ_right (n k : ℕ) (h : k ≤ n) :
    ((k : ℝ) + 1) ^ 2 * t n (k + 1) = ((n : ℝ) + k + 1) * ((n : ℝ) - k) * t n k := by
  have h1 : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = n.choose k * ((n : ℝ) - k) := by
    rw [← Nat.cast_sub h]; exact_mod_cast Nat.choose_succ_right_eq n k
  have h2 : ((n : ℝ) + k + 1) * ((n + k).choose k : ℝ) = ((n + (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + k) k
  unfold t
  linear_combination ((n + (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) * h1 - (n.choose k : ℝ) * ((n : ℝ) - k) * h2

theorem t_succ_left (n k : ℕ) (h : k ≤ n + 1) :
    ((n : ℝ) + 1 - k) * t (n + 1) k = ((n : ℝ) + 1 + k) * t n k := by
  have h1 : (n.choose k : ℝ) * ((n : ℝ) + 1) = (n + 1).choose k * ((n : ℝ) + 1 - k) := by
    have := Nat.choose_mul_succ_eq n k
    have h' : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - k := by push_cast [Nat.cast_sub h]; ring
    rw [← h']; exact_mod_cast this
  have h2 : ((n + k).choose k : ℝ) * ((n : ℝ) + k + 1) = (n + 1 + k).choose k * ((n : ℝ) + 1) := by
    have := Nat.choose_mul_succ_eq (n + k) k
    rw [show n + k + 1 - k = n + 1 by omega, show n + k + 1 = n + 1 + k by omega] at this
    have h3 : ((n + k).choose k : ℝ) * ((n + 1 + k : ℕ) : ℝ) = (n + 1 + k).choose k * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h3; linear_combination h3
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  unfold t
  linear_combination -((n : ℝ) + 1) * ((n + 1 + k).choose k : ℝ) * h1 - ((n : ℝ) + 1) * (n.choose k : ℝ) * h2

theorem c_succ_right (n k : ℕ) : c n (k + 1) = c n k + (-1) ^ k / (2 * ((k : ℝ) + 1) ^ 3 * t n (k + 1)) := by
  unfold c; rw [Finset.sum_range_succ _ k]; ring

/-- The change of `c` in the first index. -/
theorem c_succ_left (n k : ℕ) (h : k ≤ n) :
    c (n + 1) k = c n k + (-1) ^ k / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1 + k) * t n k) := by
  induction k with
  | zero => simp only [c, Finset.sum_range_succ _ n, t_zero]; simp; field_simp
  | succ k ih =>
    rw [c_succ_right, c_succ_right, ih (by omega)]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hx := t_pos (show k ≤ k + 1 + d by omega)
    have e1 := t_succ_right (k + 1 + d) k (by omega)
    have e2 := t_succ_left (k + 1 + d) (k + 1) (by omega)
    push_cast at e1 e2 ⊢
    set x := t (k + 1 + d) k
    have f1 : t (k + 1 + d) (k + 1) = (2 * k + d + 2) * (d + 1) / (k + 1) ^ 2 * x := by
      field_simp; linear_combination e1
    have f2 : t (k + 1 + d + 1) (k + 1) = (2 * k + d + 3) * (2 * k + d + 2) / (k + 1) ^ 2 * x := by
      have : ((d : ℝ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      rw [f1] at e2
      linear_combination e2
    rw [f1, f2, pow_succ]
    have g1 : (k : ℝ) + 1 + d + 1 + k ≠ 0 := by positivity
    have g2 : (k : ℝ) + 1 + d + 1 + (k + 1) ≠ 0 := by positivity
    have g3 : 2 * (k : ℝ) + d + 2 ≠ 0 := by positivity
    have g4 : 2 * (k : ℝ) + d + 3 ≠ 0 := by positivity
    have g5 : (k : ℝ) + 1 + d + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The closed form of the partial sums for `a`. -/
noncomputable def B (n k : ℕ) : ℝ := 4 * (2 * (n : ℝ) + 3) * (k * (2 * k + 1) - (2 * (n : ℝ) + 3) ^ 2) * t (n + 1) k ^ 2

/-- The three values of `t` near `(n + 1, k + 1)`, by the value there. -/
theorem t_near (k d : ℕ) :
    t (k + d + 2) (k + 1) = (2 * k + d + 3) / (d + 1) * t (k + d + 1) (k + 1) ∧
    t (k + d) (k + 1) = d / (2 * k + d + 2) * t (k + d + 1) (k + 1) ∧
    t (k + d + 1) k = (k + 1) ^ 2 / ((2 * k + d + 2) * (d + 1)) * t (k + d + 1) (k + 1) := by
  have e1 := t_succ_left (k + d + 1) (k + 1) (by omega)
  have e2 := t_succ_left (k + d) (k + 1) (by omega)
  have e3 := t_succ_right (k + d + 1) k (by omega)
  push_cast at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · field_simp; linear_combination e1
  · field_simp; linear_combination -e2
  · field_simp; linear_combination -e3

theorem partial_a (n K : ℕ) (hK : K ≤ n + 1) :
    ∑ k ∈ range (K + 1), (((n : ℝ) + 2) ^ 3 * t (n + 2) k ^ 2 - P n * t (n + 1) k ^ 2 + ((n : ℝ) + 1) ^ 3 * t n k ^ 2) = B n K := by
  induction K with
  | zero => simp [t_zero, B, P]; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
    obtain ⟨h1, h2, h3⟩ := t_near k d
    unfold B P
    rw [h1, h2, h3]
    push_cast
    field_simp
    ring

/-- The closed form of the partial sums for `b`. -/
noncomputable def A (n k : ℕ) : ℝ :=
  B n k * c (n + 1) k - 5 * (2 * (n : ℝ) + 3) * (-1) ^ k * k / (((n : ℝ) + 1) * ((n : ℝ) + 2)) * t (n + 1) k

theorem partial_b (n K : ℕ) (hK : K ≤ n + 1) :
    ∑ k ∈ range (K + 1), (((n : ℝ) + 2) ^ 3 * (t (n + 2) k ^ 2 * c (n + 2) k) - P n * (t (n + 1) k ^ 2 * c (n + 1) k)
      + ((n : ℝ) + 1) ^ 3 * (t n k ^ 2 * c n k)) = A n K := by
  induction K with
  | zero =>
    have h1 := c_succ_left (n + 1) 0 (by omega)
    have h2 := c_succ_left n 0 (by omega)
    simp only [t_zero, pow_zero, Nat.cast_zero] at h1 h2
    simp only [zero_add, Finset.sum_range_one, t_zero, A, B, P]
    rw [h1, h2]
    push_cast
    field_simp
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
    obtain ⟨h1, h2, h3⟩ := t_near k d
    have hx := t_pos (show k + 1 ≤ k + d + 1 by omega)
    have c1 := c_succ_left (k + d + 1) (k + 1) (by omega)
    have c3 := c_succ_right (k + d + 1) k
    have c2 : t (k + d) (k + 1) ^ 2 * c (k + d) (k + 1) = t (k + d) (k + 1) ^ 2 * c (k + d + 1) (k + 1)
        + t (k + d) (k + 1) * (-1) ^ k / (((k : ℝ) + d + 1) ^ 2 * (2 * k + d + 2)) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [t_eq_zero (show k + 0 < k + 1 by omega)]; simp
      · have hy := t_pos (show k + 1 ≤ k + d by omega)
        rw [c_succ_left (k + d) (k + 1) (by omega), pow_succ (-1 : ℝ) k]
        push_cast
        have g1 : (k : ℝ) + d + 1 + (k + 1) ≠ 0 := by positivity
        field_simp
        ring
    have c3' : c (k + d + 1) k = c (k + d + 1) (k + 1) - (-1) ^ k / (2 * ((k : ℝ) + 1) ^ 3 * t (k + d + 1) (k + 1)) := by
      rw [c3]; ring
    unfold A B P
    rw [c2, c1, c3', h1, h2, h3, pow_succ (-1 : ℝ) k]
    set x := t (k + d + 1) (k + 1)
    generalize c (k + d + 1) (k + 1) = y
    generalize (-1 : ℝ) ^ k = s
    push_cast
    have g1 : (k : ℝ) + d + 1 + 1 + (k + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- The last value of `t`. -/
theorem t_last (n : ℕ) : t (n + 2) (n + 2) = 2 * (2 * n + 3) / (n + 2) * t (n + 1) (n + 1) := by
  have e1 := t_succ_left (n + 1) (n + 1) (by omega)
  have e2 := t_succ_right (n + 2) (n + 1) (by omega)
  push_cast at e1 e2
  field_simp
  have : ((n : ℝ) + 2) ≠ 0 := by positivity
  apply mul_left_cancel₀ this
  linear_combination e2 + 2 * ((n : ℝ) + 2) * e1

theorem sum_ext (f : ℕ → ℝ) (n : ℕ) : ∑ k ∈ range (n + 1), t n k ^ 2 * f k = ∑ k ∈ range (n + 3), t n k ^ 2 * f k := by
  rw [Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ _ (n + 1), t_eq_zero (show n < n + 1 by omega),
    t_eq_zero (show n < n + 2 by omega)]; ring

theorem sum_ext' (f : ℕ → ℝ) (n : ℕ) : ∑ k ∈ range (n + 1), t n k ^ 2 * f k = ∑ k ∈ range (n + 2), t n k ^ 2 * f k := by
  rw [Finset.sum_range_succ _ (n + 1), t_eq_zero (show n < n + 1 by omega)]; ring

/-- **Apéry's recurrence for `a`.** -/
theorem rec_a (n : ℕ) : ((n : ℝ) + 2) ^ 3 * a (n + 2) - P n * a (n + 1) + ((n : ℝ) + 1) ^ 3 * a n = 0 := by
  have h := partial_a n (n + 1) le_rfl
  have e0 := sum_ext (fun _ => 1) n
  have e1 := sum_ext' (fun _ => 1) (n + 1)
  simp only [mul_one] at e0 e1
  unfold a
  rw [e0, e1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.sum_range_succ, h, t_eq_zero (show n + 1 < n + 2 by omega), t_eq_zero (show n < n + 2 by omega), t_last]
  unfold B
  push_cast
  field_simp
  ring

/-- **Apéry's recurrence for `b`.** -/
theorem rec_b (n : ℕ) : ((n : ℝ) + 2) ^ 3 * b (n + 2) - P n * b (n + 1) + ((n : ℝ) + 1) ^ 3 * b n = 0 := by
  have h := partial_b n (n + 1) le_rfl
  have hx := t_pos (le_refl (n + 1))
  have hc : c (n + 2) (n + 2) = c (n + 1) (n + 1) + 5 * (-1) ^ (n + 1) / (4 * ((n : ℝ) + 2) ^ 2 * (2 * n + 3) * t (n + 1) (n + 1)) := by
    have c1 := c_succ_left (n + 1) (n + 1) le_rfl
    rw [c_succ_right (n + 2) (n + 1), c1, t_last]
    push_cast
    have g : (n : ℝ) + 1 + 1 + (n + 1) ≠ 0 := by positivity
    field_simp
    ring
  unfold b
  rw [sum_ext (c n) n, sum_ext' (c (n + 1)) (n + 1), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.sum_range_succ, h, t_eq_zero (show n + 1 < n + 2 by omega),
    t_eq_zero (show n < n + 2 by omega), t_last, hc]
  unfold A B
  generalize c (n + 1) (n + 1) = y
  generalize (-1 : ℝ) ^ (n + 1) = s
  set x := t (n + 1) (n + 1)
  push_cast
  field_simp
  ring

end SixCoefficients.Zeta
