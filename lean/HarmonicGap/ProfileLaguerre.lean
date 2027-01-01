/-
The functions `φ_k(a) = e^(-a) L_k(2a)`: the differential equation `a φ'' + φ' = (a - (2k + 1)) φ`, the relation
`φ_(k+1)' - φ_k' = -(φ_(k+1) + φ_k)`, and the bound `M e^(-a/2)`.
-/
import Mathlib

namespace HarmonicGap.Laguerre

open Polynomial

/-- The Laguerre polynomial (the definition of `Profile.lean`). -/
noncomputable def lag (k : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-x) ^ j / (j.factorial : ℝ)

/-- The same as a polynomial. -/
noncomputable def q (k : ℕ) : ℝ[X] := ∑ j ∈ Finset.range (k + 1), monomial j ((k.choose j : ℝ) * (-1) ^ j / (j.factorial : ℝ))

theorem lag_eq (k : ℕ) (x : ℝ) : lag k x = (q k).eval x := by
  simp only [lag, q, eval_finsetSum, eval_monomial]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow]; ring

theorem coeff_q (k j : ℕ) : (q k).coeff j = (k.choose j : ℝ) * (-1) ^ j / (j.factorial : ℝ) := by
  simp only [q, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa using h)]; simp

theorem fact_ne (j : ℕ) : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero

theorem deriv_succ (k : ℕ) : derivative (q (k + 1)) = derivative (q k) - q k := by
  ext j
  simp only [coeff_derivative, coeff_sub, coeff_q, Nat.choose_succ_succ, Nat.factorial_succ]
  have := fact_ne j
  push_cast
  field_simp
  ring

theorem ode (k : ℕ) : X * derivative (derivative (q k)) + (1 - X) * derivative (q k) + C (k : ℝ) * q k = 0 := by
  ext j
  have h (j : ℕ) : ((k.choose (j + 1) : ℕ) : ℝ) * (j + 1) = k.choose j * (k - j) := by
    rcases le_or_gt j k with hj | hj
    · have := Nat.choose_succ_right_eq k j
      rw [← Nat.cast_sub hj]
      exact_mod_cast this
    · simp [Nat.choose_eq_zero_of_lt hj, Nat.choose_eq_zero_of_lt (hj.trans (Nat.lt_succ_self j))]
  rw [sub_mul, one_mul]
  cases j with
  | zero =>
    have := h 0
    simp [coeff_derivative, coeff_q] at this ⊢
  | succ j =>
    simp only [coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_derivative, coeff_q, coeff_zero]
    have h1 := h (j + 1)
    have := fact_ne j
    simp only [Nat.factorial_succ]
    push_cast at h1 ⊢
    field_simp
    ring_nf at h1 ⊢
    linear_combination (-1) ^ j * h1

/-- `φ_k(a) = e^(-a) L_k(2a)`. -/
noncomputable def phi (k : ℕ) (a : ℝ) : ℝ := Real.exp (-a) * lag k (2 * a)

/-- `φ_k'`. -/
noncomputable def phi1 (k : ℕ) (a : ℝ) : ℝ := Real.exp (-a) * (2 * (derivative (q k)).eval (2 * a) - (q k).eval (2 * a))

/-- `φ_k''`. -/
noncomputable def phi2 (k : ℕ) (a : ℝ) : ℝ :=
  Real.exp (-a) * (4 * (derivative (derivative (q k))).eval (2 * a) - 4 * (derivative (q k)).eval (2 * a) + (q k).eval (2 * a))

theorem hasDerivAt_exp_eval (p : ℝ[X]) (a : ℝ) : HasDerivAt (fun a => Real.exp (-a) * p.eval (2 * a))
    (Real.exp (-a) * (2 * (derivative p).eval (2 * a) - p.eval (2 * a))) a := by
  have h1 : HasDerivAt (fun a : ℝ => p.eval (2 * a)) ((derivative p).eval (2 * a) * 2) a :=
    HasDerivAt.comp a (p.hasDerivAt (2 * a)) (by simpa using (hasDerivAt_id a).const_mul 2)
  refine ((hasDerivAt_neg a).exp.mul h1).congr_deriv ?_
  ring

theorem hasDerivAt_phi (k : ℕ) (a : ℝ) : HasDerivAt (phi k) (phi1 k a) a := by
  have : phi k = fun a => Real.exp (-a) * (q k).eval (2 * a) := funext fun a => by rw [phi, lag_eq]
  rw [this]
  exact hasDerivAt_exp_eval _ _

theorem hasDerivAt_phi1 (k : ℕ) (a : ℝ) : HasDerivAt (phi1 k) (phi2 k a) a := by
  have : phi1 k = fun a => Real.exp (-a) * (2 * derivative (q k) - q k).eval (2 * a) := funext fun a => by simp [phi1]
  rw [this]
  refine (hasDerivAt_exp_eval _ _).congr_deriv ?_
  simp [phi2]
  ring

theorem continuous_phi (k : ℕ) : Continuous (phi k) := continuous_iff_continuousAt.2 fun a => (hasDerivAt_phi k a).continuousAt

theorem continuous_phi1 (k : ℕ) : Continuous (phi1 k) := continuous_iff_continuousAt.2 fun a => (hasDerivAt_phi1 k a).continuousAt

theorem continuous_phi2 (k : ℕ) : Continuous (phi2 k) := by unfold phi2; fun_prop

theorem phi_zero (k : ℕ) : phi k 0 = 1 := by
  rw [phi, lag_eq, mul_zero, ← coeff_zero_eq_eval_zero, coeff_q]; simp

theorem phi_ode (k : ℕ) (a : ℝ) : a * phi2 k a + phi1 k a = a * phi k a - (2 * k + 1) * phi k a := by
  have := congrArg (eval (2 * a)) (ode k)
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C, eval_zero] at this
  rw [phi, phi1, phi2, lag_eq]
  linear_combination 2 * Real.exp (-a) * this

theorem phi1_succ (k : ℕ) (a : ℝ) : phi1 (k + 1) a = phi1 k a - phi (k + 1) a - phi k a := by
  rw [phi1, phi1, phi, phi, lag_eq, lag_eq, deriv_succ, eval_sub]
  ring

theorem phi_bound (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ a, 0 ≤ a → |phi k a| ≤ M * Real.exp (-(a / 2)) := by
  refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * 4 ^ j, by positivity, fun a ha => ?_⟩
  have h : |lag k (2 * a)| ≤ (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * 4 ^ j) * Real.exp (a / 2) := by
    rw [lag, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have := Real.pow_div_factorial_le_exp (a / 2) (by positivity) j
    calc |(k.choose j : ℝ) * (-(2 * a)) ^ j / (j.factorial : ℝ)| = (k.choose j : ℝ) * 4 ^ j * ((a / 2) ^ j / (j.factorial : ℝ)) := by
          rw [abs_div, abs_mul, abs_pow, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * a), Nat.abs_cast, Nat.abs_cast,
            show 2 * a = 4 * (a / 2) by ring, mul_pow]
          ring
      _ ≤ _ := by gcongr
  rw [phi, abs_mul, Real.abs_exp]
  calc _ ≤ Real.exp (-a) * ((∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * 4 ^ j) * Real.exp (a / 2)) := by gcongr
    _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * 4 ^ j) * (Real.exp (-a) * Real.exp (a / 2)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem phi1_bound (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ a, 0 ≤ a → |phi1 k a| ≤ M * Real.exp (-(a / 2)) := by
  induction k with
  | zero =>
    obtain ⟨M, hM, h⟩ := phi_bound 0
    refine ⟨M, hM, fun a ha => ?_⟩
    have : phi1 0 a = -phi 0 a := by simp [phi1, phi, lag_eq, q]
    rw [this, abs_neg]
    exact h a ha
  | succ k ih =>
    obtain ⟨M, hM, h⟩ := ih
    obtain ⟨M₁, hM₁, h₁⟩ := phi_bound k
    obtain ⟨M₂, hM₂, h₂⟩ := phi_bound (k + 1)
    refine ⟨M + M₂ + M₁, by positivity, fun a ha => ?_⟩
    rw [phi1_succ]
    calc _ ≤ |phi1 k a| + |phi (k + 1) a| + |phi k a| := (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
      _ ≤ _ := by linarith [h a ha, h₁ a ha, h₂ a ha]

end HarmonicGap.Laguerre
