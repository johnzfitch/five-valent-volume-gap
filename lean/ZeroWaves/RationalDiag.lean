/-
The leading coefficient of the source solutions at the corner of the light cone, as a function of `X = cosh s` on the diagonal `X = cos t`.
It is a polynomial that solves a differential equation of the second order. Here are the pieces for one separation constant.
-/
import ZeroWaves.RationalModes

namespace ZeroWaves

open Polynomial

/-- `(2 X)^k p((1 + X²) / (2 X))`. -/
noncomputable def hP (k : ℕ) (p : ℚ[X]) : ℚ[X] := ∑ i ∈ Finset.range (k + 1), C (p.coeff i) * ((1 + X ^ 2) ^ i * (2 * X) ^ (k - i))

lemma hP_eval {k : ℕ} {p : ℚ[X]} (hp : p.natDegree ≤ k) {x : ℚ} (hx : x ≠ 0) :
    (hP k p).eval x = (2 * x) ^ k * p.eval ((1 + x ^ 2) / (2 * x)) := by
  rw [hP, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, eval_ofNat]
  have h2 : (2 * x) ≠ 0 := by positivity
  rw [div_pow]
  have : (2 * x) ^ k = (2 * x) ^ (k - i) * (2 * x) ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [this]; field_simp

lemma hP_eval_zero (k : ℕ) (p : ℚ[X]) : (hP k p).eval 0 = p.coeff k := by
  rw [hP, eval_finsetSum, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have : k - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [this]

lemma X_mul_derivative_pow (k : ℕ) : X * derivative ((2 * X : ℚ[X]) ^ k) = (k : ℚ[X]) * (2 * X) ^ k := by
  rcases k with _ | k
  · simp
  · rw [derivative_pow_succ, derivative_mul, derivative_X, derivative_ofNat]; simp only [C_add, C_eq_natCast, C_1]; push_cast; ring

lemma hP_deriv {k : ℕ} {p : ℚ[X]} (hp : p.natDegree ≤ k) :
    X * derivative (hP k p) = (k : ℚ[X]) * hP k p + (X ^ 2 - 1) * hP (k - 1) (derivative p) := by
  rcases k with _ | k
  · have h1 : p.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hP, coeff_derivative, h1]
  · rw [Nat.add_sub_cancel, hP, hP, derivative_sum, Finset.sum_range_succ', mul_add, Finset.sum_range_succ' _ (k + 1), mul_add, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have e1 := X_mul_derivative_pow (k + 1 - (i + 1))
      have hc : ((k + 1 - (i + 1) : ℕ) : ℚ[X]) = k - i := by rw [show k + 1 - (i + 1) = k - i by omega, Nat.cast_sub hi]
      rw [hc] at e1
      rw [coeff_derivative, derivative_C_mul, derivative_mul, derivative_pow_succ]
      rw [show k + 1 - (i + 1) = k - i by omega] at e1 ⊢
      simp only [derivative_add, derivative_one, derivative_X_pow, C_mul, C_add, C_eq_natCast, C_1]
      push_cast
      linear_combination C (p.coeff (i + 1)) * (1 + X ^ 2) ^ (i + 1) * e1
    · have e1 := X_mul_derivative_pow (k + 1)
      rw [derivative_C_mul, pow_zero, one_mul, Nat.sub_zero]
      linear_combination C (p.coeff 0) * e1

/-- The pointwise data of `hP`: with `w = (2 x)^k` and the values `H, H1, H2` of `p, p', p''` at `(1 + x²) / (2 x)`. -/
lemma hP_data {k : ℕ} {p : ℚ[X]} (hp : p.natDegree ≤ k) {x : ℚ} (hx : x ≠ 0) :
    x * (derivative (hP k p)).eval x = (2 * x) ^ k * (k * p.eval ((1 + x ^ 2) / (2 * x)) +
        (x ^ 2 - 1) / (2 * x) * (derivative p).eval ((1 + x ^ 2) / (2 * x))) ∧
      x * (derivative (derivative (hP k p))).eval x = (2 * x) ^ k * (((k : ℚ) - 1) / x * (k * p.eval ((1 + x ^ 2) / (2 * x)) +
        (x ^ 2 - 1) / (2 * x) * (derivative p).eval ((1 + x ^ 2) / (2 * x))) + (derivative p).eval ((1 + x ^ 2) / (2 * x)) +
        (x ^ 2 - 1) / (2 * x ^ 2) * ((k - 1) * (derivative p).eval ((1 + x ^ 2) / (2 * x)) +
        (x ^ 2 - 1) / (2 * x) * (derivative (derivative p)).eval ((1 + x ^ 2) / (2 * x)))) := by
  have h2x : (2 * x) ≠ 0 := by positivity
  have aux : ∀ {q : ℚ[X]}, q.natDegree ≤ k → (hP (k - 1) (derivative q)).eval x = (2 * x) ^ k / (2 * x) * (derivative q).eval ((1 + x ^ 2) / (2 * x)) := by
    intro q hq
    rcases k with _ | k
    · have : derivative q = 0 := by rw [eq_C_of_natDegree_le_zero hq]; simp
      simp [this, hP]
    · rw [Nat.add_sub_cancel, hP_eval ((natDegree_derivative_le q).trans (by omega)) hx, pow_succ]; field_simp; ring
  have d1 : x * (derivative (hP k p)).eval x = k * (hP k p).eval x + (x ^ 2 - 1) * (hP (k - 1) (derivative p)).eval x := by
    have h := congrArg (eval x) (hP_deriv hp); simpa using h
  have d2 : x * (derivative (derivative (hP k p))).eval x + (derivative (hP k p)).eval x =
      k * (derivative (hP k p)).eval x + (2 * x * (hP (k - 1) (derivative p)).eval x + (x ^ 2 - 1) * (derivative (hP (k - 1) (derivative p))).eval x) := by
    have h := congrArg (fun q => eval x (derivative q)) (hP_deriv hp)
    simp only [derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_X_pow, derivative_natCast, eval_add, eval_mul,
      eval_sub, eval_pow, eval_X, eval_one, eval_natCast, eval_zero, eval_C, one_mul, zero_mul] at h
    linear_combination h
  have d3 : x * (derivative (hP (k - 1) (derivative p))).eval x = ((k : ℚ) - 1) * (hP (k - 1) (derivative p)).eval x +
      (x ^ 2 - 1) * ((2 * x) ^ k / (2 * x) / (2 * x) * (derivative (derivative p)).eval ((1 + x ^ 2) / (2 * x))) := by
    rcases k with _ | k
    · have : derivative p = 0 := by rw [eq_C_of_natDegree_le_zero hp]; simp
      simp [this, hP]
    · have hd : (derivative p).natDegree ≤ k := (natDegree_derivative_le p).trans (by omega)
      have h := congrArg (eval x) (hP_deriv hd)
      have e : (hP (k - 1) (derivative (derivative p))).eval x = (2 * x) ^ (k + 1) / (2 * x) / (2 * x) * (derivative (derivative p)).eval ((1 + x ^ 2) / (2 * x)) := by
        rcases k with _ | k
        · have : derivative (derivative p) = 0 := by rw [eq_C_of_natDegree_le_zero hd]; simp
          simp [this, hP]
        · rw [Nat.add_sub_cancel, hP_eval ((natDegree_derivative_le _).trans (by omega)) hx, pow_succ, pow_succ]; field_simp; ring
      simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_natCast, e] at h
      rw [Nat.add_sub_cancel]; push_cast
      linear_combination h
  rw [aux hp] at d1 d2 d3
  rw [hP_eval hp hx] at d1
  have hG1 : (derivative (hP k p)).eval x = (k * ((2 * x) ^ k * p.eval ((1 + x ^ 2) / (2 * x))) +
      (x ^ 2 - 1) * ((2 * x) ^ k / (2 * x) * (derivative p).eval ((1 + x ^ 2) / (2 * x)))) / x := by rw [eq_div_iff hx]; linear_combination d1
  have hG3 : (derivative (hP (k - 1) (derivative p))).eval x = (((k : ℚ) - 1) * ((2 * x) ^ k / (2 * x) * (derivative p).eval ((1 + x ^ 2) / (2 * x))) +
      (x ^ 2 - 1) * ((2 * x) ^ k / (2 * x) / (2 * x) * (derivative (derivative p)).eval ((1 + x ^ 2) / (2 * x)))) / x := by
    rw [eq_div_iff hx]; linear_combination d3
  constructor
  · rw [d1]; field_simp
  · rw [hG3, hG1] at d2
    linear_combination (norm := (field_simp; ring)) d2

end ZeroWaves
