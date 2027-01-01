/-
The denominators of Apéry's sequences: `a n` is an integer, and `2 * lcm (1..n) ^ 3 * b n` is an integer. The key is the divisibility
`m * C(n,m) ∣ lcm (1..n)`, which follows from the harmonic triangle of Leibniz, `1/(m C(n,m)) + 1/((m+1) C(n,m+1)) = 1/(m C(n-1,m))`.
-/
import Mathlib
import SixCoefficients.ZetaRec

namespace SixCoefficients.Zeta

open Finset Nat Chebyshev

/-- The integers inside `ℝ`. -/
noncomputable def ints : Subring ℝ := (Int.castRingHom ℝ).range

theorem nat_mem (n : ℕ) : (n : ℝ) ∈ ints := ⟨n, by simp⟩

theorem lcm_dvd_lcm {m n : ℕ} (h : m ≤ n) : lcmUpto m ∣ lcmUpto n :=
  Finset.lcm_mono (Finset.Icc_subset_Icc_right h)

theorem dvd_lcmUpto {m n : ℕ} (h1 : 1 ≤ m) (h : m ≤ n) : m ∣ lcmUpto n :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨h1, h⟩)

theorem div_mem {m n : ℕ} (h : m ∣ n) (hm : m ≠ 0) : (n : ℝ) / m ∈ ints := by
  obtain ⟨q, rfl⟩ := h
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [show ((m * q : ℕ) : ℝ) / m = q by push_cast; field_simp]
  exact nat_mem q

theorem lcm_div_mem_of_le {m n : ℕ} {x : ℝ} (h : m ≤ n) (hx : (lcmUpto m : ℝ) * x ∈ ints) : (lcmUpto n : ℝ) * x ∈ ints := by
  have h1 := div_mem (lcm_dvd_lcm h) (lcmUpto_ne_zero m)
  have h2 : (lcmUpto m : ℝ) ≠ 0 := by exact_mod_cast lcmUpto_ne_zero m
  rw [show (lcmUpto n : ℝ) * x = (lcmUpto n : ℝ) / lcmUpto m * (lcmUpto m * x) by field_simp]
  exact ints.mul_mem h1 hx

/-- The harmonic triangle of Leibniz. -/
theorem leibniz (n m : ℕ) (h : m + 1 ≤ n) :
    (1 : ℝ) / ((m + 2) * (n + 1).choose (m + 2)) = 1 / ((m + 1) * n.choose (m + 1)) - 1 / ((m + 1) * (n + 1).choose (m + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have e1 : ((m + 1 + d + 1).choose (m + 2) : ℝ) * (m + 2) = (m + 1 + d + 1).choose (m + 1) * (d + 1) := by
    have := Nat.choose_succ_right_eq (m + 1 + d + 1) (m + 1)
    rw [show m + 1 + d + 1 - (m + 1) = d + 1 by omega] at this
    exact_mod_cast this
  have e2 : ((m + 1 + d).choose (m + 1) : ℝ) * (m + d + 2) = (m + 1 + d + 1).choose (m + 1) * (d + 1) := by
    have := Nat.choose_mul_succ_eq (m + 1 + d) (m + 1)
    rw [show m + 1 + d + 1 - (m + 1) = d + 1 by omega, show m + 1 + d + 1 = m + d + 2 by omega] at this
    rw [show m + 1 + d + 1 = m + d + 2 by omega]
    exact_mod_cast this
  have hx : (0 : ℝ) < (m + 1 + d + 1).choose (m + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  set x := ((m + 1 + d + 1).choose (m + 1) : ℝ)
  have f1 : ((m + 1 + d + 1).choose (m + 2) : ℝ) = x * (d + 1) / (m + 2) := by field_simp; linear_combination e1
  have f2 : ((m + 1 + d).choose (m + 1) : ℝ) = x * (d + 1) / (m + d + 2) := by field_simp; linear_combination e2
  rw [f1, f2]
  field_simp
  ring

/-- `m C(n,m)` divides `lcm (1..n)`, written with a quotient. -/
theorem lcm_div_choose (m : ℕ) : ∀ n, m + 1 ≤ n → (lcmUpto n : ℝ) * (1 / ((m + 1) * n.choose (m + 1))) ∈ ints := by
  induction m with
  | zero =>
    intro n hn
    have := div_mem (dvd_lcmUpto hn le_rfl) (by omega)
    simpa [div_eq_mul_inv] using this
  | succ m ih =>
    intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have h := leibniz n m (by omega)
    have h1 := lcm_div_mem_of_le (Nat.le_succ n) (ih n (by omega))
    have h2 := ih (n + 1) (by omega)
    have h3 := ints.sub_mem h1 h2
    rw [← mul_sub, ← h] at h3
    push_cast
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring]
    exact h3

theorem t_mem (n k : ℕ) : t n k ∈ ints := ints.mul_mem (nat_mem _) (nat_mem _)

theorem a_mem (n : ℕ) : a n ∈ ints := ints.sum_mem fun k _ => ints.pow_mem (t_mem n k) 2

/-- One term of `c`. -/
theorem term_mem {n k m : ℕ} (hk : k ≤ n) (hm : m + 1 ≤ k) :
    (lcmUpto n : ℝ) ^ 3 * (t n k / (((m : ℝ) + 1) ^ 3 * t n (m + 1))) ∈ ints := by
  have h1 := lcm_div_choose m n (by omega)
  have h2 := lcm_div_mem_of_le hk (lcm_div_choose m k hm)
  have h3 := div_mem (dvd_lcmUpto (show 1 ≤ m + 1 by omega) (show m + 1 ≤ n by omega)) (by omega)
  have e : ((n + k).choose k : ℝ) * k.choose (m + 1) = (n + k).choose (k - (m + 1)) * (n + (m + 1)).choose (m + 1) := by
    have := Nat.choose_mul (n := n + k) (k := k) (s := k - (m + 1)) (by omega)
    rw [Nat.choose_symm hm, show n + k - (k - (m + 1)) = n + (m + 1) by omega, show k - (k - (m + 1)) = m + 1 by omega] at this
    exact_mod_cast this
  have p1 : (0 : ℝ) < k.choose (m + 1) := by exact_mod_cast Nat.choose_pos hm
  have p2 : (0 : ℝ) < n.choose (m + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have p3 : (0 : ℝ) < (n + (m + 1)).choose (m + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h := ints.mul_mem (ints.mul_mem (ints.mul_mem h1 h2) h3) (ints.mul_mem (nat_mem (n.choose k)) (nat_mem ((n + k).choose (k - (m + 1)))))
  convert h using 1
  unfold t
  push_cast
  field_simp
  linear_combination (lcmUpto n : ℝ) ^ 3 * (n.choose k : ℝ) * e

/-- `2 lcm (1..n) ^ 3 b n` is an integer. -/
theorem b_mem (n : ℕ) : 2 * (lcmUpto n : ℝ) ^ 3 * b n ∈ ints := by
  unfold b
  rw [Finset.mul_sum]
  refine ints.sum_mem fun k hk => ?_
  have hk : k ≤ n := by rw [Finset.mem_range] at hk; omega
  have h1 : 2 * (lcmUpto n : ℝ) ^ 3 * ∑ m ∈ range n, 1 / ((m : ℝ) + 1) ^ 3 ∈ ints := by
    rw [Finset.mul_sum]
    refine ints.sum_mem fun m hm => ?_
    rw [Finset.mem_range] at hm
    have h3 := div_mem (dvd_lcmUpto (show 1 ≤ m + 1 by omega) (show m + 1 ≤ n by omega)) (by omega)
    have h := ints.mul_mem (nat_mem 2) (ints.pow_mem h3 3)
    convert h using 1
    push_cast
    field_simp
  have h2 : 2 * (lcmUpto n : ℝ) ^ 3 * (t n k * ∑ m ∈ range k, (-1) ^ m / (2 * ((m : ℝ) + 1) ^ 3 * t n (m + 1))) ∈ ints := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine ints.sum_mem fun m hm => ?_
    rw [Finset.mem_range] at hm
    have h := ints.mul_mem (ints.pow_mem (ints.neg_mem ints.one_mem) m) (term_mem hk (show m + 1 ≤ k by omega))
    convert h using 1
    have := t_pos (show m + 1 ≤ n by omega)
    field_simp
  have h := ints.add_mem (ints.mul_mem (ints.pow_mem (t_mem n k) 2) h1) (ints.mul_mem (t_mem n k) h2)
  convert h using 1
  unfold c
  ring

end SixCoefficients.Zeta
