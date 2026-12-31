/-
"Square-root growth for four outer spins of bounded diameter", Section 2: every solution of the model equation far out is
a regular solution on the whole cone plus a solution that grows at most like the power `3/8` in the normalized gauge.
Induction on the bottom label by the ladder.
-/
import SquareRootGrowth.DiamFirstBasisBound
import SquareRootGrowth.DiamFirstBase

namespace SquareRootGrowth.Diam.First

open Finset Polynomial

/-- The basic regular solutions. -/
noncomputable def Bd (r m k : ℕ) : ℝ[X] := (X - 1) ^ r * Bs m k

lemma Bd_lt {r m k : ℕ} (h : k < m) : Bd r m k = 0 := by unfold Bd; rw [Bs_lt h, mul_zero]

lemma Bd_row {r m : ℕ} (h : r < m) (k : ℕ) : IsRow k (Bd r m k) := by
  by_cases hk : m ≤ k
  · obtain ⟨h1, h2⟩ := Bs_row (m := m) k
    refine ⟨by unfold Bd; rw [mul_coeff_zero, h1, mul_zero], natDegree_mul_le.trans ?_⟩
    have h3 : ((X - 1 : ℝ[X]) ^ r).natDegree ≤ r := by
      refine natDegree_pow_le.trans ?_
      rw [show (X - 1 : ℝ[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
    omega
  · rw [Bd_lt (by omega)]; exact isRow_zero k

lemma Bd_sol (r : ℕ) {m : ℕ} (hm : 1 ≤ m) : Sol m m (Bd r m) := fun p hp => by
  have := Bs_sol hm p hp
  unfold Bd; linear_combination (X - 1) ^ r * this

lemma Bd_lad (r m : ℕ) : Lad (m + 1) (Bd (r + 1) (m + 1)) fun k => C (-(2 * (m : ℝ) + 1)⁻¹) * Bd r m k := by
  intro p hp
  have hm : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have h := Bs_lad m hp
  have e : C (2 * (m : ℝ) + 1) * C (-(2 * (m : ℝ) + 1)⁻¹) = -1 := by
    rw [← C_mul, show (2 * (m : ℝ) + 1) * -(2 * (m : ℝ) + 1)⁻¹ = -1 by field_simp, C_neg, C_1]
  refine mul_left_cancel₀ (C_ne hm) ?_
  unfold Bd
  linear_combination (X - 1) ^ (r + 1) * (-h) + C (2 * (p : ℝ) + 1) * (1 - X) * (X - 1) ^ r * Bs m p * e

lemma basis_bound (r : ℕ) : ∀ m, r ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, m + 1 ≤ k →
    nrm ((1 - X) * Bd r (m + 1) k) ≤ C * (k : ℝ) ^ (2 * m + 1 - r) ∧
      nrm (Bd r (m + 1) (k + 1) - X * Bd r (m + 1) (k - 1)) ≤ C * (k : ℝ) ^ (2 * m + 1 - r) := by
  induction r with
  | zero =>
    intro m _
    obtain ⟨c, C, hc, hC, h⟩ := ev_Bs_bounds m
    refine ⟨C * (2 ^ (2 * m + 1) + 2), by positivity, fun k hk => ?_⟩
    have h1 := h k hk; have h2 := h (k + 1) (by omega)
    have h3 := Bs_var m hk; have h4 := Bs_dstep m hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have h5 : (((k + 1 : ℕ)) : ℝ) ^ (2 * m + 1) ≤ 2 ^ (2 * m + 1) * (k : ℝ) ^ (2 * m + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
    have h6 := mul_le_mul_of_nonneg_left h5 hC.le
    have h7 : 0 ≤ C * (2 ^ (2 * m + 1) * (k : ℝ) ^ (2 * m + 1)) := by positivity
    have h8 : 0 ≤ C * (k : ℝ) ^ (2 * m + 1) := by positivity
    unfold Bd; simp only [pow_zero, one_mul, Nat.sub_zero]
    rw [h4]
    constructor
    · linarith [h1.2]
    · linarith [h1.2, h2.2]
  | succ r ih =>
    intro m hr
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    obtain ⟨C₀, hC, h⟩ := ih n (by omega)
    set A := nrm ((1 - X) * Bd (r + 1) (n + 1 + 1) (n + 1 + 1)) with hA
    have hA0 : 0 ≤ A := nrm_nonneg _
    refine ⟨A + 3 * C₀ + (4 * C₀ + 4 * ((n + 1 : ℕ) : ℝ) * C₀), by positivity, fun k hk => ?_⟩
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    set e := 2 * n + 1 - r with he
    rw [show 2 * (n + 1) + 1 - (r + 1) = e + 1 by omega]
    have hE : 0 < (k : ℝ) ^ e := by positivity
    have hE1 : 1 ≤ (k : ℝ) ^ (e + 1) := one_le_pow₀ hk1
    have hL := Bd_lad r (n + 1)
    set κ : ℝ := -(2 * ((n + 1 : ℕ) : ℝ) + 1)⁻¹ with hκ
    have hκ1 : |κ| ≤ 1 := by
      rw [hκ, abs_neg, abs_inv, abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    have ua : ∀ j, n + 1 ≤ j → nrm ((1 - X) * (C κ * Bd r (n + 1) j)) ≤ C₀ * (j : ℝ) ^ e := fun j hj => by
      rw [show (1 - X) * (C κ * Bd r (n + 1) j) = C κ * ((1 - X) * Bd r (n + 1) j) by ring, nrm_C_mul]
      exact (mul_le_of_le_one_left (nrm_nonneg _) hκ1).trans (h j hj).1
    have ut : ∀ j, n + 1 ≤ j → nrm (C κ * Bd r (n + 1) (j + 1) - X * (C κ * Bd r (n + 1) (j - 1))) ≤ C₀ * (j : ℝ) ^ e :=
      fun j hj => by
        rw [show C κ * Bd r (n + 1) (j + 1) - X * (C κ * Bd r (n + 1) (j - 1)) =
          C κ * (Bd r (n + 1) (j + 1) - X * Bd r (n + 1) (j - 1)) by ring, nrm_C_mul]
        exact (mul_le_of_le_one_left (nrm_nonneg _) hκ1).trans (h j hj).2
    have hT : nrm (Bd (r + 1) (n + 1 + 1) (k + 1) - X * Bd (r + 1) (n + 1 + 1) (k - 1)) ≤ 3 * C₀ * (k : ℝ) ^ (e + 1) := by
      rw [hL.dstep hk]
      calc _ ≤ (3 * (k : ℝ)) * (C₀ * (k : ℝ) ^ e) :=
            mul_le_mul (by linarith) (ua k (by omega)) (nrm_nonneg _) (by positivity)
        _ = _ := by ring
    have hn0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have z1 : 0 ≤ C₀ * (k : ℝ) ^ (e + 1) := by positivity
    have z2 : 0 ≤ 4 * ((n + 1 : ℕ) : ℝ) * C₀ * (k : ℝ) ^ (e + 1) := by positivity
    have z3 : 0 ≤ A * (k : ℝ) ^ (e + 1) := by positivity
    constructor
    · rcases Nat.eq_or_lt_of_le hk with h0 | h0
      · subst h0
        have : A * 1 ≤ A * ((n + 1 + 1 : ℕ) : ℝ) ^ (e + 1) := mul_le_mul_of_nonneg_left hE1 hA0
        rw [← hA]
        linarith
      · have hu := Lad.up (m := n + 1) (fun j => (Bd_row (by omega) j).C_mul κ) (Bd_sol (r + 1) (by omega)) hL
          (p := k) (by omega) (by omega)
        have w1 := ut k (by omega)
        have w2 : nrm ((1 - X) * (C κ * Bd r (n + 1) (k - 1))) ≤ C₀ * (k : ℝ) ^ e := by
          refine (ua (k - 1) (by omega)).trans ?_
          have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
          gcongr
        have w3 : 2 * ((k : ℝ) + 1) * nrm (C κ * Bd r (n + 1) (k + 1) - X * (C κ * Bd r (n + 1) (k - 1))) ≤
            4 * k * (C₀ * (k : ℝ) ^ e) := mul_le_mul (by linarith) w1 (nrm_nonneg _) (by positivity)
        have w4 := mul_le_mul_of_nonneg_left w2 (show 0 ≤ 4 * ((n + 1 : ℕ) : ℝ) * k by positivity)
        have e1 : 4 * (k : ℝ) * (C₀ * (k : ℝ) ^ e) = 4 * (C₀ * (k : ℝ) ^ (e + 1)) := by ring
        have e2 : 4 * ((n + 1 : ℕ) : ℝ) * k * (C₀ * (k : ℝ) ^ e) = 4 * ((n + 1 : ℕ) : ℝ) * C₀ * (k : ℝ) ^ (e + 1) := by ring
        rw [e1] at w3; rw [e2] at w4
        linarith
    · linarith

/-- The same bound for all the basic solutions of a level. -/
lemma basis_bound' (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ r < m, ∀ k : ℕ, m ≤ k →
    nrm ((1 - X) * Bd r m k) ≤ C * (k : ℝ) ^ (2 * m - 1 - r) ∧
      nrm (Bd r m (k + 1) - X * Bd r m (k - 1)) ≤ C * (k : ℝ) ^ (2 * m - 1 - r) := by
  rcases m with _ | m
  · exact ⟨1, one_pos, fun r hr => absurd hr (by omega)⟩
  have h : ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧ (r ≤ m → ∀ k : ℕ, m + 1 ≤ k →
      nrm ((1 - X) * Bd r (m + 1) k) ≤ C * (k : ℝ) ^ (2 * m + 1 - r) ∧
      nrm (Bd r (m + 1) (k + 1) - X * Bd r (m + 1) (k - 1)) ≤ C * (k : ℝ) ^ (2 * m + 1 - r)) := by
    intro r
    by_cases hr : r ≤ m
    · obtain ⟨C, hC, h⟩ := basis_bound r m hr; exact ⟨C, hC, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hr⟩
  choose C hC h using h
  refine ⟨∑ r ∈ range (m + 1), C r, sum_pos (fun r _ => hC r) ⟨0, by simp⟩, fun r hr k hk => ?_⟩
  have h1 : C r ≤ ∑ r ∈ range (m + 1), C r := single_le_sum (fun i _ => (hC i).le) (mem_range.2 hr)
  have h2 := h r (by omega) k hk
  rw [show 2 * (m + 1) - 1 - r = 2 * m + 1 - r by omega]
  have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (k : ℝ) ^ (2 * m + 1 - r) by positivity)
  exact ⟨h2.1.trans h3, h2.2.trans h3⟩

end SquareRootGrowth.Diam.First
