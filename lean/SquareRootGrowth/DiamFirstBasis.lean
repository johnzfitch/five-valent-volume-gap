/-
"Square-root growth for four outer spins of bounded diameter", Section 2: the regular homogeneous solutions of the model
equation. With `c_a = (m + 1/2)_a / a!` the solution of the bottom label `m` with the first row at one site is the product
`c_a c_b`, `a + b = k - m` (a Gegenbauer polynomial). The other solutions are its differences along the rows.
-/
import SquareRootGrowth.DiamFirstLadder

namespace SquareRootGrowth.Diam.First

open Finset Polynomial

/-- `(m + 1/2)_a / a!`. -/
noncomputable def cg (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | a + 1 => (2 * (a : ℝ) + 2 * m + 1) / (2 * (a + 1)) * cg m a

lemma cg_zero (m : ℕ) : cg m 0 = 1 := rfl

lemma cg_pos (m a : ℕ) : 0 < cg m a := by
  induction a with
  | zero => simp [cg]
  | succ a ih => rw [cg]; positivity

lemma cg_succ (m a : ℕ) : 2 * ((a : ℝ) + 1) * cg m (a + 1) = (2 * (a : ℝ) + 2 * m + 1) * cg m a := by
  rw [cg]; field_simp

lemma cg_mono {m : ℕ} (hm : 1 ≤ m) (a : ℕ) : cg m a ≤ cg m (a + 1) := by
  have h1 := cg_succ m a; have h2 := cg_pos m a
  have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  by_contra h
  push Not at h
  nlinarith

lemma cg_raise (m a : ℕ) : (2 * (m : ℝ) + 1) * cg (m + 1) a = (2 * a + 2 * m + 1) * cg m a := by
  induction a with
  | zero => simp [cg]
  | succ a ih =>
    have h1 := cg_succ (m + 1) a; have h2 := cg_succ m a
    have ha : (0 : ℝ) < 2 * ((a : ℝ) + 1) := by positivity
    push_cast at *
    refine mul_left_cancel₀ ha.ne' ?_
    linear_combination (2 * (m : ℝ) + 1) * h1 + (2 * (a : ℝ) + 2 * (m + 1) + 1) * ih - (2 * ((a : ℝ) + 1) + 2 * m + 1) * h2

lemma cg_raise' (m a : ℕ) : (2 * (m : ℝ) + 1) * cg (m + 1) a = 2 * (a + 1) * cg m (a + 1) := by
  rw [cg_raise, cg_succ]

/-- The row of the products. -/
noncomputable def Cf (m n : ℕ) : ℝ[X] := ∑ a ∈ range (n + 1), monomial a (cg m a * cg m (n - a))

lemma Cf_coeff (m n a : ℕ) : (Cf m n).coeff a = if a ≤ n then cg m a * cg m (n - a) else 0 := by
  unfold Cf
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [sum_ite_eq' (range (n + 1)) a]
  simp

lemma Cf_coeff_add (m a b : ℕ) : (Cf m (a + b)).coeff a = cg m a * cg m b := by
  rw [Cf_coeff, ite_eq_left (Nat.le_add_right a b), Nat.add_sub_cancel_left]

lemma Cf_coeff_lt (m : ℕ) {n a : ℕ} (h : n < a) : (Cf m n).coeff a = 0 := by
  rw [Cf_coeff, ite_eq_right (by omega)]

lemma Cf_coeff_zero (m n : ℕ) : (Cf m n).coeff 0 = cg m n := by
  have := Cf_coeff_add m 0 n
  rwa [zero_add, cg_zero, one_mul] at this

lemma Cf_nonneg (m n a : ℕ) : 0 ≤ (Cf m n).coeff a := by
  rw [Cf_coeff]; split_ifs
  · exact (mul_pos (cg_pos _ _) (cg_pos _ _)).le
  · exact le_rfl

lemma Cf_deg (m n : ℕ) : (Cf m n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]; exact fun a ha => Cf_coeff_lt m ha

lemma Cf_zero (m : ℕ) : Cf m 0 = 1 := by simp [Cf, cg]

lemma Cf_one (m : ℕ) : C 2 * Cf m 1 = C (2 * (m : ℝ) + 1) * ((1 + X) * Cf m 0) := by
  rw [Cf_zero]
  have h : 2 * cg m 1 = 2 * m + 1 := by have := cg_succ m 0; simp [cg] at this ⊢; linarith
  have e : Cf m 1 = C (cg m 1) * (1 + X) := by
    simp [Cf, sum_range_succ, cg, ← C_mul_X_eq_monomial]; ring
  rw [e, ← h, C_mul]; ring

/-- The three-term recurrence. -/
lemma Cf_rec (m n : ℕ) : C (2 * ((n : ℝ) + 2)) * Cf m (n + 2) + C (2 * ((n : ℝ) + 1 + 2 * m)) * (X * Cf m n) =
    C (2 * (n : ℝ) + 2 * m + 3) * ((1 + X) * Cf m (n + 1)) := by
  ext a
  rw [add_mul, one_mul, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_add]
  rcases a with _ | a
  · rw [mul_coeff_zero, mul_coeff_zero, coeff_X_zero, Cf_coeff_zero, Cf_coeff_zero]
    have := cg_succ m (n + 1)
    have e := Cf_coeff_zero m (n + 1)
    push_cast at *; linear_combination this - (2 * (n : ℝ) + 2 * m + 3) * e
  · rw [coeff_X_mul, coeff_X_mul]
    rcases lt_trichotomy a (n + 1) with h | h | h
    · obtain ⟨b, rfl⟩ : ∃ b, n = a + b := ⟨n - a, by omega⟩
      rw [show a + b + 2 = (a + 1) + (b + 1) by ring, Cf_coeff_add, Cf_coeff_add, show a + b + 1 = (a + 1) + b by ring,
        Cf_coeff_add, show a + 1 + b = a + (b + 1) by ring, Cf_coeff_add]
      have h1 := cg_succ m a; have h2 := cg_succ m b
      have ha : (0 : ℝ) < 2 * ((a : ℝ) + 1) := by positivity
      have hb : (0 : ℝ) < 2 * ((b : ℝ) + 1) := by positivity
      have e1 : cg m (a + 1) = (2 * (a : ℝ) + 2 * m + 1) * cg m a / (2 * (a + 1)) := by rw [← h1]; field_simp
      have e2 : cg m (b + 1) = (2 * (b : ℝ) + 2 * m + 1) * cg m b / (2 * (b + 1)) := by rw [← h2]; field_simp
      rw [e1, e2]; push_cast; field_simp; ring
    · subst h
      rw [show n + 2 = n + 1 + 1 + 0 by ring, Cf_coeff_add, Cf_coeff_lt m (show n < n + 1 by omega),
        Cf_coeff_lt m (show n + 1 < n + 1 + 1 by omega), show (Cf m (n + 1)).coeff (n + 1) = _ from Cf_coeff_add m (n + 1) 0]
      have := cg_succ m (n + 1)
      push_cast at *; linear_combination cg m 0 * this
    · rw [Cf_coeff_lt m (show n + 2 < a + 1 by omega), Cf_coeff_lt m (show n < a by omega),
        Cf_coeff_lt m (show n + 1 < a + 1 by omega), Cf_coeff_lt m (show n + 1 < a by omega)]
      ring

/-- The conjugate of the product is the product one level below. -/
lemma Cf_lad (m n : ℕ) : C (2 * (m : ℝ) + 1) * (Cf (m + 1) (n + 1) - X * Cf (m + 1) (n - 1) * C (if n = 0 then 0 else 1)) =
    C (2 * (n : ℝ) + 2 * m + 3) * Cf m (n + 1) := by
  ext a
  rw [coeff_C_mul, coeff_C_mul, coeff_sub, coeff_mul_C]
  have hm : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  rcases a with _ | a
  · rw [mul_coeff_zero, coeff_X_zero, Cf_coeff_zero, Cf_coeff_zero]
    have := cg_raise m (n + 1)
    have e := Cf_coeff_zero m (n + 1)
    push_cast at *; linear_combination this - (2 * (n : ℝ) + 2 * m + 3) * e
  · rw [coeff_X_mul]
    rcases lt_trichotomy a n with h | h | h
    · obtain ⟨b, rfl⟩ : ∃ b, n = a + b + 1 := ⟨n - a - 1, by omega⟩
      rw [ite_eq_right (by omega), show a + b + 1 + 1 = (a + 1) + (b + 1) by ring, Cf_coeff_add, Cf_coeff_add,
        Nat.add_sub_cancel, Cf_coeff_add]
      have h1 := cg_raise m (a + 1); have h2 := cg_raise m (b + 1)
      have h3 := cg_raise' m a; have h4 := cg_raise' m b
      refine mul_left_cancel₀ hm.ne' ?_
      push_cast at *
      linear_combination (2 * (m : ℝ) + 1) * cg (m + 1) (b + 1) * h1 + (2 * ((a : ℝ) + 1) + 2 * m + 1) * cg m (a + 1) * h2
        - (2 * (m : ℝ) + 1) * cg (m + 1) b * h3 - 2 * ((a : ℝ) + 1) * cg m (a + 1) * h4
    · subst h
      rw [show (Cf (m + 1) (a + 1)).coeff (a + 1) = _ from Cf_coeff_add (m + 1) (a + 1) 0,
        show (Cf m (a + 1)).coeff (a + 1) = _ from Cf_coeff_add m (a + 1) 0]
      have e : (Cf (m + 1) (a - 1)).coeff a * (if a = 0 then 0 else 1) = 0 := by
        split_ifs with h
        · rw [mul_zero]
        · rw [Cf_coeff_lt _ (by omega), zero_mul]
      have := cg_raise m (a + 1)
      rw [e]; simp only [cg] at *
      push_cast at *; linear_combination this
    · rw [Cf_coeff_lt (m + 1) (show n + 1 < a + 1 by omega), Cf_coeff_lt (m + 1) (show n - 1 < a by omega),
        Cf_coeff_lt m (show n + 1 < a + 1 by omega)]
      ring

/-- The rows of the basic solution with the bottom label `m`. -/
noncomputable def Bs (m k : ℕ) : ℝ[X] := if m ≤ k then X * Cf m (k - m) else 0

lemma Bs_add (m n : ℕ) : Bs m (m + n) = X * Cf m n := by
  unfold Bs; rw [ite_eq_left (Nat.le_add_right m n), Nat.add_sub_cancel_left]
lemma Bs_lt {m k : ℕ} (h : k < m) : Bs m k = 0 := by unfold Bs; rw [ite_eq_right (by omega)]
lemma Bs_self (m : ℕ) : Bs m m = X := by have := Bs_add m 0; rwa [add_zero, Cf_zero, mul_one] at this

lemma Bs_nonneg (m k a : ℕ) : 0 ≤ (Bs m k).coeff a := by
  unfold Bs; split_ifs
  · rcases a with _ | a
    · simp
    · rw [coeff_X_mul]; exact Cf_nonneg _ _ _
  · simp

/-- The support of a row: `k - m + 1` sites. -/
lemma Bs_row {m : ℕ} (k : ℕ) : (Bs m k).coeff 0 = 0 ∧ (Bs m k).natDegree ≤ k + 1 - m := by
  unfold Bs; split_ifs with h
  · refine ⟨by simp, natDegree_mul_le.trans ?_⟩
    rw [natDegree_X]; have := Cf_deg m (k - m); omega
  · simp

lemma Bs_sol {m : ℕ} (hm : 1 ≤ m) : Sol m m (Bs m) := by
  intro p hp
  obtain ⟨n, rfl⟩ : ∃ n, p = m + n := ⟨p - m, by omega⟩
  rcases n with _ | n
  · rw [add_zero, Bs_lt (show m - 1 < m by omega), Bs_add, Bs_self]
    have := Cf_one m
    rw [Cf_zero] at this
    rw [show 2 * ((m : ℝ) - m + 1) = 2 by ring]
    linear_combination X * this
  · rw [show m + (n + 1) + 1 = m + (n + 2) by ring, show m + (n + 1) - 1 = m + n by omega, Bs_add, Bs_add, Bs_add]
    have := Cf_rec m n
    rw [show 2 * (((m + (n + 1) : ℕ) : ℝ) - m + 1) = 2 * ((n : ℝ) + 2) by push_cast; ring,
      show 2 * (((m + (n + 1) : ℕ) : ℝ) + m) = 2 * ((n : ℝ) + 1 + 2 * m) by push_cast; ring,
      show 2 * ((m + (n + 1) : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 2 * m + 3 by push_cast; ring]
    linear_combination X * this

lemma Bs_lad (m : ℕ) {p : ℕ} (hp : m + 1 ≤ p) :
    C (2 * (m : ℝ) + 1) * (Bs (m + 1) (p + 1) - X * Bs (m + 1) (p - 1)) = C (2 * (p : ℝ) + 1) * Bs m p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = m + (n + 1) := ⟨p - m - 1, by omega⟩
  have h := Cf_lad m n
  rw [show m + (n + 1) + 1 = m + 1 + (n + 1) by ring, Bs_add, Bs_add,
    show 2 * ((m + (n + 1) : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 2 * m + 3 by push_cast; ring]
  rcases n with _ | n
  · rw [Bs_lt (by omega)]
    simp only [ite_true, map_zero, mul_zero, sub_zero] at h ⊢
    linear_combination X * h
  · rw [show m + (n + 1 + 1) - 1 = m + 1 + n by omega, Bs_add]
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, map_one, mul_one] at h ⊢
    linear_combination X * h

end SquareRootGrowth.Diam.First
