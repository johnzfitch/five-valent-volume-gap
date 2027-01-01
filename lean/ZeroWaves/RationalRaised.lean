/-
The raised functions are the starting functions times the polynomials of `RationalPoly.lean` in `tanh`, and they solve the equation
`f'' = (κ² - (d² - 1/4) sech²) f`.
-/
import ZeroWaves.RationalTrace

namespace ZeroWaves

open Polynomial

lemma tanh_deriv (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.tanh = Real.sinh / Real.cosh := by ext y; simp [Real.tanh_eq_sinh_div_cosh]
  rw [e]
  refine h.congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp

lemma sechPow_pos (j : ℕ) (x : ℝ) : 0 < sechPow j x := Real.rpow_pos_of_pos (by have := Real.cosh_pos x; positivity) _

lemma sechPow_deriv (j : ℕ) (x : ℝ) : HasDerivAt (sechPow j) (-((j : ℝ) + 1 / 2) * Real.tanh x * sechPow j x) x := by
  have hc := Real.cosh_pos x
  have h1 : HasDerivAt (fun x => 1 / Real.cosh x) (-(Real.sinh x) / Real.cosh x ^ 2) x := by
    simpa only [one_div] using (Real.hasDerivAt_cosh x).fun_inv hc.ne'
  have h := h1.rpow_const (p := (j : ℝ) + 1 / 2) (Or.inl (by positivity))
  refine h.congr_deriv ?_
  rw [sechPow, Real.rpow_sub_one (by positivity), Real.tanh_eq_sinh_div_cosh]
  field_simp

lemma sechPow_mul (j : ℕ) (p : ℚ[X]) (x : ℝ) : HasDerivAt (fun x => sechPow j x * aeval (Real.tanh x) p)
    (sechPow j x * aeval (Real.tanh x) ((1 - X ^ 2) * derivative p - ((j : ℚ[X]) + C (1 / 2)) * X * p)) x := by
  have h := (sechPow_deriv j x).fun_mul ((p.hasDerivAt_aeval (Real.tanh x)).comp x (tanh_deriv x))
  refine h.congr_deriv ?_
  simp; ring

lemma exp_mul (j : ℕ) (p : ℚ[X]) (x : ℝ) : HasDerivAt (fun y => Real.exp (-((j : ℝ) + 1 / 2) * y) * aeval (Real.tanh y) p)
    (Real.exp (-((j : ℝ) + 1 / 2) * x) * aeval (Real.tanh x) ((1 - X ^ 2) * derivative p - ((j : ℚ[X]) + C (1 / 2)) * p)) x := by
  have h1 : HasDerivAt (fun y => Real.exp (-((j : ℝ) + 1 / 2) * y)) (Real.exp (-((j : ℝ) + 1 / 2) * x) * (-((j : ℝ) + 1 / 2) * 1)) x :=
    ((hasDerivAt_id x).const_mul _).exp
  have h := h1.fun_mul ((p.hasDerivAt_aeval (Real.tanh x)).comp x (tanh_deriv x))
  refine h.congr_deriv ?_
  simp; ring

lemma raised_sech (j k : ℕ) : raised (sechPow j) (j + 1) k = fun x => sechPow j x * aeval (Real.tanh x) (gA j k) := by
  induction k with
  | zero => ext x; simp [raised, gA]
  | succ k ih =>
    ext x
    rw [raised, ih]
    beta_reduce
    rw [(sechPow_mul j (gA j k) x).deriv, gA_succ]
    simp [map_ofNat]; ring

lemma raised_exp (j k : ℕ) : raised (fun y => Real.exp (-((j : ℝ) + 1 / 2) * y)) (1 / 2) k =
    fun y => Real.exp (-((j : ℝ) + 1 / 2) * y) * aeval (Real.tanh y) (gC j k) := by
  induction k with
  | zero => ext x; simp [raised, gC]
  | succ k ih =>
    ext x
    rw [raised, ih]
    beta_reduce
    rw [(exp_mul j (gC j k) x).deriv, gC_succ]
    simp; ring

lemma uFactor_eq (m j : ℕ) : uFactor m j = fun x => sechPow j x * aeval (Real.tanh x) (aP m j) := raised_sech j _

lemma vFactor_eq (dn j : ℕ) : vFactor dn j = fun y =>
    (if Even dn then sechPow j y else Real.exp (-((j : ℝ) + 1 / 2) * y)) * aeval (Real.tanh y) (cP dn j) := by
  unfold vFactor cP; split_ifs
  · exact raised_sech j _
  · exact raised_exp j _

/-- `f'' = (κ² - (d² - 1/4) sech²) f`. -/
def Sol (κ d : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ f1 : ℝ → ℝ, (∀ x, HasDerivAt f (f1 x) x) ∧ ∀ x, HasDerivAt f1 ((κ ^ 2 - (d ^ 2 - 1 / 4) * (1 - Real.tanh x ^ 2)) * f x) x

lemma sol_sech (j k : ℕ) : Sol (j + 1 / 2) (j + 1 + k) fun x => sechPow j x * aeval (Real.tanh x) (gA j k) := by
  refine ⟨_, sechPow_mul j _, fun x => (sechPow_mul j _ x).congr_deriv ?_⟩
  have h := congrArg (aeval (Real.tanh x)) (gA_ode j k)
  simp only [derivative_mul, derivative_X_pow, derivative_one, derivative_X, derivative_natCast, derivative_C,
    map_add, map_sub, map_mul, map_pow, map_one, map_natCast, map_ofNat, aeval_X, aeval_C, map_zero, eq_ratCast] at h ⊢
  push_cast
  linear_combination (sechPow j x * (1 - Real.tanh x ^ 2)) * h

lemma sol_exp (j k : ℕ) : Sol (j + 1 / 2) (1 / 2 + k) fun y => Real.exp (-((j : ℝ) + 1 / 2) * y) * aeval (Real.tanh y) (gC j k) := by
  refine ⟨_, exp_mul j _, fun x => (exp_mul j _ x).congr_deriv ?_⟩
  have h := congrArg (aeval (Real.tanh x)) (gC_ode j k)
  simp only [derivative_mul, derivative_X_pow, derivative_one, derivative_natCast, derivative_C,
    map_add, map_sub, map_mul, map_pow, map_one, map_natCast, map_ofNat, aeval_X, aeval_C, map_zero, eq_ratCast] at h ⊢
  push_cast at h ⊢
  linear_combination (Real.exp (-((j : ℝ) + 1 / 2) * x) * (1 - Real.tanh x ^ 2)) * h

lemma sol_u {m j : ℕ} (hj : j < m) : Sol (j + 1 / 2) m (uFactor m j) := by
  have h := sol_sech j (m - 1 - j)
  rw [uFactor_eq]
  unfold aP
  convert h using 1
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

lemma sol_v {dn j : ℕ} (hj : Even dn → 2 * j < dn) : Sol (j + 1 / 2) (dn / 2) (vFactor dn j) := by
  rw [vFactor_eq]
  unfold cP
  split_ifs with he
  · convert sol_sech j (dn / 2 - 1 - j) using 1
    obtain ⟨n, rfl⟩ := he
    have := hj ⟨n, rfl⟩
    rw [show (n + n) / 2 = n by omega, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  · convert sol_exp j (dn / 2) using 1
    obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.mp he
    rw [show (2 * n + 1) / 2 = n by omega]; push_cast; ring

end ZeroWaves
