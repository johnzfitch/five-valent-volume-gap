/-
The polynomials behind the raising steps: `u_m = sech^κ x · A(tanh x)` and, for half-odd `n`, `v_n = e^{-κ y} · C(tanh y)`.
Their differential equations, the relations between neighbouring separation constants, values at `1` and leading coefficients.
-/
import ZeroWaves.Defs

namespace ZeroWaves

open Polynomial

/-- The polynomial after `k` raising steps from `sech^{j + 1/2}` at the index `j + 1`. -/
noncomputable def gA (j : ℕ) : ℕ → ℚ[X]
  | 0 => 1
  | k + 1 => (X ^ 2 - 1) * derivative (gA j k) + (2 * (j : ℚ[X]) + 2 + (k : ℚ[X])) * X * gA j k

/-- The polynomial after `k` raising steps from `e^{-(j + 1/2) y}` at the index `1/2`. -/
noncomputable def gC (j : ℕ) : ℕ → ℚ[X]
  | 0 => 1
  | k + 1 => (X ^ 2 - 1) * derivative (gC j k) + ((j : ℚ[X]) + C (1 / 2) + ((k : ℚ[X]) + 1) * X) * gC j k

lemma gA_succ (j k : ℕ) : gA j (k + 1) = (X ^ 2 - 1) * derivative (gA j k) + (2 * (j : ℚ[X]) + 2 + (k : ℚ[X])) * X * gA j k := rfl

lemma gC_succ (j k : ℕ) :
    gC j (k + 1) = (X ^ 2 - 1) * derivative (gC j k) + ((j : ℚ[X]) + C (1 / 2) + ((k : ℚ[X]) + 1) * X) * gC j k := rfl

lemma gA_ode (j k : ℕ) : (1 - X ^ 2) * derivative (derivative (gA j k)) - (2 * (j : ℚ[X]) + 3) * X * derivative (gA j k)
    + (k : ℚ[X]) * ((k : ℚ[X]) + 2 * (j : ℚ[X]) + 2) * gA j k = 0 := by
  induction k with
  | zero => simp [gA]
  | succ k ih =>
    have h := congrArg derivative ih
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X, derivative_one, derivative_X_pow, derivative_natCast,
      derivative_ofNat, derivative_zero, C_eq_natCast] at h
    simp only [gA, derivative_add, derivative_sub, derivative_mul, derivative_X, derivative_one, derivative_X_pow, derivative_natCast,
      derivative_ofNat, derivative_zero, C_eq_natCast]
    push_cast at h ⊢
    linear_combination X * (2 * (j : ℚ[X]) + (k : ℚ[X]) + 4) * ih + (X ^ 2 - 1) * h

lemma gC_ode (j k : ℕ) : (1 - X ^ 2) * derivative (derivative (gC j k)) - 2 * ((j : ℚ[X]) + C (1 / 2) + X) * derivative (gC j k)
    + (k : ℚ[X]) * ((k : ℚ[X]) + 1) * gC j k = 0 := by
  induction k with
  | zero => simp [gC]
  | succ k ih =>
    have h := congrArg derivative ih
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X, derivative_one, derivative_X_pow, derivative_natCast,
      derivative_ofNat, derivative_zero, C_eq_natCast, derivative_C] at h
    simp only [gC, derivative_add, derivative_sub, derivative_mul, derivative_X, derivative_one, derivative_X_pow, derivative_natCast,
      derivative_zero, C_eq_natCast, derivative_C]
    push_cast at h ⊢
    linear_combination ((j : ℚ[X]) + C (1 / 2) + ((k : ℚ[X]) + 3) * X) * ih + (X ^ 2 - 1) * h

/-- Up one separation constant. -/
lemma gA_up (j k : ℕ) : derivative (gA j (k + 1)) = 2 * ((j : ℚ[X]) + 1) * ((k : ℚ[X]) + 1) * gA (j + 1) k := by
  induction k with
  | zero => simp [gA]; ring
  | succ k ih =>
    have h0 := gA_ode j (k + 1)
    have h1 := congrArg derivative ih
    simp only [derivative_add, derivative_mul, derivative_one, derivative_natCast, derivative_ofNat] at h1
    have hk : ((k : ℚ[X]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    apply mul_left_cancel₀ hk
    rw [gA_succ j (k + 1), gA_succ (j + 1) k]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X, derivative_one, derivative_X_pow, derivative_natCast,
      derivative_ofNat, C_eq_natCast]
    push_cast at h0 h1 ⊢
    linear_combination h0 + ((k : ℚ[X]) + 2) * (X ^ 2 - 1) * h1 + ((k : ℚ[X]) + 2) * (2 * (j : ℚ[X]) + 4 + (k : ℚ[X])) * X * ih

/-- Down one separation constant. -/
lemma gA_down (j k : ℕ) : 2 * ((j : ℚ[X]) + 1) * ((1 - X ^ 2) * derivative (gA (j + 1) k) - (2 * (j : ℚ[X]) + 3) * X * gA (j + 1) k) =
    -((k : ℚ[X]) + 2 * (j : ℚ[X]) + 3) * gA j (k + 1) := by
  have h0 := gA_ode j (k + 1)
  rw [gA_up] at h0
  simp only [derivative_add, derivative_mul, derivative_one, derivative_natCast, derivative_ofNat] at h0
  have hk : ((k : ℚ[X]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  apply mul_left_cancel₀ hk
  push_cast at h0 ⊢
  linear_combination h0

lemma C_half : (C (1 / 2) : ℚ[X]) * 2 = 1 := by
  rw [show (2 : ℚ[X]) = C 2 from rfl, ← C_mul]; norm_num

lemma half_ne (a b : ℕ) : (a : ℚ[X]) - ((b : ℚ[X]) + C (1 / 2)) ≠ 0 := by
  intro h
  have h2 : (2 * (a : ℤ) - 2 * b - 1 : ℚ[X]) = 0 := by push_cast; linear_combination 2 * h + C_half
  have h3 : (2 * (a : ℤ) - 2 * b - 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

/-- Up one separation constant, half-odd case. -/
lemma gC_up (j k : ℕ) : (1 + X) * derivative (gC j k) - ((j : ℚ[X]) + C (1 / 2)) * gC j k =
    ((k : ℚ[X]) - ((j : ℚ[X]) + C (1 / 2))) * gC (j + 1) k := by
  induction k with
  | zero => simp [gC]
  | succ k ih =>
    have h0 := gC_ode j k
    have h1 := congrArg derivative ih
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X, derivative_one, derivative_natCast, derivative_C] at h1
    apply mul_left_cancel₀ (half_ne k j)
    rw [gC_succ j k, gC_succ (j + 1) k]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X, derivative_one, derivative_X_pow, derivative_natCast,
      C_eq_natCast, derivative_C]
    push_cast at h0 h1 ⊢
    linear_combination (1 + X) * h0 + ((k : ℚ[X]) + 1 - ((j : ℚ[X]) + C (1 / 2))) * ((X ^ 2 - 1) * h1 +
      ((j : ℚ[X]) + C (1 / 2) + 1 + ((k : ℚ[X]) + 1) * X) * ih)

/-- Down one separation constant, half-odd case. -/
lemma gC_down (j k : ℕ) : (1 - X) * derivative (gC (j + 1) k) - ((j : ℚ[X]) + 1 + C (1 / 2)) * gC (j + 1) k =
    -((j : ℚ[X]) + 1 + C (1 / 2) + (k : ℚ[X])) * gC j k := by
  induction k with
  | zero => simp [gC]
  | succ k ih =>
    have h0 := gC_ode (j + 1) k
    have h1 := congrArg derivative ih
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X, derivative_one, derivative_natCast, derivative_C,
      derivative_neg] at h1
    have hk : ((j : ℚ[X]) + 1 + C (1 / 2) + (k : ℚ[X])) ≠ 0 := by
      intro h
      have h2 : (2 * (j : ℤ) + 2 * k + 3 : ℚ[X]) = 0 := by push_cast; linear_combination 2 * h - C_half
      have h3 : (2 * (j : ℤ) + 2 * k + 3 : ℤ) = 0 := by exact_mod_cast h2
      omega
    apply mul_left_cancel₀ hk
    rw [gC_succ j k, gC_succ (j + 1) k]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X, derivative_one, derivative_X_pow, derivative_natCast,
      C_eq_natCast, derivative_C]
    push_cast at h0 h1 ⊢
    linear_combination (1 - X) * h0 + ((k : ℚ[X]) + 2 + (j : ℚ[X]) + C (1 / 2)) * ((X ^ 2 - 1) * h1 +
      ((j : ℚ[X]) + C (1 / 2) + ((k : ℚ[X]) + 1) * X) * ih)

/-! ### Values, parity, leading coefficients -/

lemma gA_eval_one_pos (j k : ℕ) : 0 < (gA j k).eval 1 := by
  induction k with
  | zero => simp [gA]
  | succ k ih => simp only [gA_succ, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_natCast, eval_ofNat]; norm_num; positivity

lemma gC_eval_one_pos (j k : ℕ) : 0 < (gC j k).eval 1 := by
  induction k with
  | zero => simp [gC]
  | succ k ih => simp only [gC_succ, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_natCast, eval_C]; norm_num; positivity

lemma gA_comp_neg (j k : ℕ) : (gA j k).comp (-X) = (-1) ^ k * gA j k := by
  induction k with
  | zero => simp [gA]
  | succ k ih =>
    have h := congrArg derivative ih
    rw [derivative_comp] at h
    have e : derivative ((-1 : ℚ[X]) ^ k * gA j k) = (-1) ^ k * derivative (gA j k) := by
      rw [show ((-1 : ℚ[X]) ^ k) = C ((-1) ^ k) by simp, derivative_C_mul]
    rw [e] at h
    simp only [derivative_neg, derivative_X] at h
    rw [gA_succ]
    simp only [add_comp, mul_comp, sub_comp, pow_comp, X_comp, one_comp, natCast_comp, ofNat_comp, ih]
    linear_combination (-(X ^ 2 - 1)) * h

lemma gA_natDegree (j k : ℕ) : (gA j k).natDegree ≤ k ∧ 0 < (gA j k).coeff k := by
  induction k with
  | zero => simp [gA]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hd : (derivative (gA j k)).natDegree ≤ k - 1 := (natDegree_derivative_le _).trans (by omega)
    have e : gA j (k + 1) = X * (X * derivative (gA j k)) - derivative (gA j k) + C (2 * (j : ℚ) + 2 + k) * (X * gA j k) := by
      rw [gA_succ]; simp only [C_add, C_mul, C_eq_natCast]; rw [show (C 2 : ℚ[X]) = 2 from rfl]; ring
    have hd0 : (derivative (gA j k)).coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨?_, ?_⟩
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      obtain ⟨N, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
      have a1 : (gA j k).coeff (N + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [e]
      simp only [coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_derivative, a1]
      rw [coeff_eq_zero_of_natDegree_lt (show (gA j k).natDegree < N + 2 + 1 by omega)]
      simp
    · rw [e]
      simp only [coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, hd0]
      rcases k with _ | k
      · simp [gA]; positivity
      · simp only [coeff_X_mul, coeff_derivative, sub_zero]; positivity

lemma gC_natDegree (j k : ℕ) : (gC j k).natDegree ≤ k ∧ 0 < (gC j k).coeff k := by
  induction k with
  | zero => simp [gC]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hd : (derivative (gC j k)).natDegree ≤ k - 1 := (natDegree_derivative_le _).trans (by omega)
    have e : gC j (k + 1) = X * (X * derivative (gC j k)) - derivative (gC j k) + C ((j : ℚ) + 1 / 2) * gC j k
        + C ((k : ℚ) + 1) * (X * gC j k) := by
      rw [gC_succ]; simp only [C_add, C_eq_natCast, C_1]; ring
    have hd0 : (derivative (gC j k)).coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hd1 : (gC j k).coeff (k + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨?_, ?_⟩
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      obtain ⟨N, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
      have a1 : (gC j k).coeff (N + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have a2 : (gC j k).coeff (N + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [e]
      simp only [coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_derivative, a1, a2]
      rw [coeff_eq_zero_of_natDegree_lt (show (gC j k).natDegree < N + 2 + 1 by omega)]
      simp
    · rw [e]
      simp only [coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, hd0, hd1]
      rcases k with _ | k
      · simp [gC]
      · simp only [coeff_X_mul, coeff_derivative]; push_cast; norm_num; positivity

/-- The leading coefficients of neighbours. -/
lemma gA_lead (j k : ℕ) : (gA j (k + 1)).coeff (k + 1) = 2 * ((j : ℚ) + 1) * (gA (j + 1) k).coeff k := by
  have h := congrArg (fun p => coeff p k) (gA_up j k)
  have e : 2 * ((j : ℚ[X]) + 1) * ((k : ℚ[X]) + 1) * gA (j + 1) k = C (2 * ((j : ℚ) + 1) * ((k : ℚ) + 1)) * gA (j + 1) k := by
    simp only [C_add, C_mul, C_eq_natCast, C_1]; rfl
  simp only [e, coeff_C_mul, coeff_derivative] at h
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  apply mul_right_cancel₀ hk
  linear_combination h

end ZeroWaves
