/-
Tools for `connection`: the unperturbed solution on the left, `2^{-z} u^{z/2} (1 - u)^{(m+1/2)/2} ₂F₁(A, B; 1 + z; u)` with `u = sech²(w/2)`,
written in the variable `q = e^{-w}`: `u = 4q / (1 + q)²`, `1 - u = (1 - q)² / (1 + q)²`.
-/
import PhaseRule.ConnectionPower
import PhaseRule.ConnectionCoeff

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- `u = sech²(w/2)`. -/
noncomputable def uu (w : ℂ) : ℂ := 4 * exp (-w) / (1 + exp (-w)) ^ 2

/-- The derivative of `u`. -/
noncomputable def uu' (w : ℂ) : ℂ := -4 * exp (-w) * (1 - exp (-w)) / (1 + exp (-w)) ^ 3

/-- The factor in front of the series. -/
noncomputable def pf (m : ℕ) (z w : ℂ) : ℂ := exp (-(z / 2) * w) * (1 + exp (-w)) ^ (-z - m - 1 / 2 : ℂ) * (1 - exp (-w)) ^ (m + 1 / 2 : ℂ)

/-- Its logarithmic derivative. -/
noncomputable def lf (m : ℕ) (z w : ℂ) : ℂ :=
  -(z / 2) + (z + m + 1 / 2) * exp (-w) / (1 + exp (-w)) + (m + 1 / 2) * exp (-w) / (1 - exp (-w))

section
variable {w : ℂ} (hw : w ∈ RH)
include hw

theorem slit : 1 + exp (-w) ∈ slitPlane ∧ 1 - exp (-w) ∈ slitPlane := by
  have h := norm_expneg_lt hw
  exact ⟨mem_slitPlane_of_norm_lt_one h, by rw [sub_eq_add_neg]; exact mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])⟩

theorem hasDerivAt_q : HasDerivAt (fun w => exp (-w)) (-exp (-w)) w := by
  simpa using (hasDerivAt_neg w).cexp

theorem hasDerivAt_uu : HasDerivAt uu (uu' w) w := by
  have h1 := slitPlane_ne_zero (slit hw).1
  have hq := hasDerivAt_q hw
  refine ((hq.const_mul 4).fun_div ((hq.const_add 1).fun_pow 2) (pow_ne_zero 2 h1)).congr_deriv ?_
  unfold uu'
  field_simp
  push_cast
  ring

theorem hasDerivAt_uu' : HasDerivAt uu' (4 * exp (-w) * (exp (-w) ^ 2 - 4 * exp (-w) + 1) / (1 + exp (-w)) ^ 4) w := by
  have h1 := slitPlane_ne_zero (slit hw).1
  have hq := hasDerivAt_q hw
  refine (((hq.const_mul (-4)).fun_mul (hq.const_sub 1)).fun_div ((hq.const_add 1).fun_pow 3) (pow_ne_zero 3 h1)).congr_deriv ?_
  field_simp
  push_cast
  ring

theorem hasDerivAt_pf (m : ℕ) (z : ℂ) : HasDerivAt (pf m z) (pf m z w * lf m z w) w := by
  obtain ⟨s1, s2⟩ := slit hw
  have h1 := slitPlane_ne_zero s1
  have h2 := slitPlane_ne_zero s2
  have hq := hasDerivAt_q hw
  have e0 : HasDerivAt (fun w => exp (-(z / 2) * w)) (exp (-(z / 2) * w) * -(z / 2)) w := by
    simpa using ((hasDerivAt_id w).const_mul (-(z / 2))).cexp
  have e1 := (hq.const_add 1).cpow_const (c := (-z - m - 1 / 2 : ℂ)) s1
  have e2 := (hq.const_sub 1).cpow_const (c := (m + 1 / 2 : ℂ)) s2
  rw [cpow_sub _ _ h1, cpow_one] at e1
  rw [cpow_sub _ _ h2, cpow_one] at e2
  refine ((e0.fun_mul e1).fun_mul e2).congr_deriv ?_
  unfold pf lf
  field_simp
  ring

theorem hasDerivAt_lf (m : ℕ) (z : ℂ) : HasDerivAt (lf m z)
    (-((z + m + 1 / 2) * exp (-w) / (1 + exp (-w)) ^ 2) - (m + 1 / 2) * exp (-w) / (1 - exp (-w)) ^ 2) w := by
  obtain ⟨s1, s2⟩ := slit hw
  have h1 := slitPlane_ne_zero s1
  have h2 := slitPlane_ne_zero s2
  have hq := hasDerivAt_q hw
  refine ((((hq.const_mul (z + m + 1 / 2 : ℂ)).fun_div (hq.const_add 1) h1).const_add (-(z / 2))).fun_add
    ((hq.const_mul (m + 1 / 2 : ℂ)).fun_div (hq.const_sub 1) h2)).congr_deriv ?_
  field_simp
  ring

end

/-- The coefficients of the hypergeometric series. -/
noncomputable def gco (m : ℕ) (n : ℝ) (z : ℂ) : ℕ → ℂ := gaussCoeff ((1 + z + m + n) / 2) ((1 + z + m - n) / 2) (1 + z)

/-- The unperturbed solution near infinity. -/
noncomputable def gs (m : ℕ) (n : ℝ) (z w : ℂ) : ℂ := pf m z w * psum (gco m n z) (uu w)

theorem gaussCoeff_succ (A B C : ℂ) (n : ℕ) : gaussCoeff A B C (n + 1) = (A + n) / (C + n) * ((B + n) / (1 + n)) * gaussCoeff A B C n := by
  unfold gaussCoeff
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ, div_mul_div_comm, div_mul_div_comm]
  push_cast
  congr 1 <;> ring

theorem ne_neg {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) : 1 + z + n ≠ 0 := fun h => hz (by
  have := congrArg Complex.im h
  simpa using this)

theorem tendsto_quot (A C : ℂ) : Tendsto (fun n : ℕ => (A + n) / (C + n)) atTop (𝓝 1) := by
  have := tendsto_add_mul_div_add_mul_atTop_nhds A C (1 : ℂ) one_ne_zero
  simpa using this

theorem gco_conv (m : ℕ) (n : ℝ) (z : ℂ) : Conv (gco m n z) 1 :=
  conv_of_ratio (gaussCoeff_succ _ _ _) ((tendsto_quot _ _).mul (tendsto_quot _ _)) (by simp) (Or.inr (by simp))

theorem gco_rec (m : ℕ) (n : ℝ) {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    ((1 + z) + k) * (k + 1) * gco m n z (k + 1) = ((1 + z + m + n) / 2 + k) * ((1 + z + m - n) / 2 + k) * gco m n z k := by
  have h1 := ne_neg hz k
  have h2 : (1 + k : ℂ) ≠ 0 := by exact_mod_cast (by omega : 1 + k ≠ 0)
  unfold gco
  rw [gaussCoeff_succ]
  field_simp
  ring

/-- The first derivative divided by the factor. -/
noncomputable def gs' (m : ℕ) (n : ℝ) (z w : ℂ) : ℂ := lf m z w * psum (gco m n z) (uu w) + uu' w * psum (dco (gco m n z)) (uu w)

theorem hasDerivAt_gs (m : ℕ) (n : ℝ) (z : ℂ) {w : ℂ} (hw : w ∈ RH) (hu : ‖uu w‖ < 1) : HasDerivAt (gs m n z) (pf m z w * gs' m n z w) w := by
  have hY := ((gco_conv m n z).hasDerivAt hu).comp w (hasDerivAt_uu hw)
  refine ((hasDerivAt_pf hw m z).mul hY).congr_deriv ?_
  simp only [gs', Function.comp]; ring

/-- The equation at `ρ = 0`. -/
theorem gs_ode (m : ℕ) (n lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) {w : ℂ} (hw : w ∈ RH) (hu : ‖uu w‖ < 1) :
    HasDerivAt (fun w => pf m z w * gs' m n z w) (qL m n lam 0 (z ^ 2 / 4) w * gs m n z w) w := by
  obtain ⟨s1, s2⟩ := slit hw
  have h1 := slitPlane_ne_zero s1
  have h2 := slitPlane_ne_zero s2
  have hc := gco_conv m n z
  have hY := (hc.hasDerivAt hu).comp w (hasDerivAt_uu hw)
  have hY' := (hc.dco.hasDerivAt hu).comp w (hasDerivAt_uu hw)
  have h3 := (hasDerivAt_pf hw m z).mul (((hasDerivAt_lf hw m z).mul hY).add ((hasDerivAt_uu' hw).mul hY'))
  refine h3.congr_deriv ?_
  have hode := gauss_ode hc (gco_rec m n hz) hu
  have hcosh : cosh w = (exp (-w) + (exp (-w))⁻¹) / 2 := by rw [cosh, exp_neg, inv_inv]; ring
  have hq0 : exp (-w) ≠ 0 := exp_ne_zero _
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp, gs, qL, coeff]
  generalize psum (gco m n z) (uu w) = Y at *
  generalize psum (dco (gco m n z)) (uu w) = Y' at *
  generalize psum (dco (dco (gco m n z))) (uu w) = Y'' at *
  generalize pf m z w = P
  rw [hcosh]
  unfold uu at hode
  unfold lf uu'
  set q := exp (-w)
  have c1 : (q + q⁻¹) / 2 - 1 = (1 - q) ^ 2 / (2 * q) := by field_simp; ring
  have c2 : (q + q⁻¹) / 2 + 1 = (1 + q) ^ 2 / (2 * q) := by field_simp; ring
  rw [c1, c2]
  have e3 : (4 * q / (1 + q) ^ 2) * ((4 * q / (1 + q) ^ 2) * (1 - 4 * q / (1 + q) ^ 2) * Y'') =
      (4 * q / (1 + q) ^ 2) * ((1 + z + m + n) / 2 * ((1 + z + m - n) / 2) * Y - (1 + z - ((1 + z + m + n) / 2 + (1 + z + m - n) / 2 + 1) * (4 * q / (1 + q) ^ 2)) * Y') := by
    linear_combination (4 * q / (1 + q) ^ 2) * hode
  have e4 : (-4 * q * (1 - q) / (1 + q) ^ 3) * (Y'' * (-4 * q * (1 - q) / (1 + q) ^ 3)) = (4 * q / (1 + q) ^ 2) * ((4 * q / (1 + q) ^ 2) * (1 - 4 * q / (1 + q) ^ 2) * Y'') := by
    field_simp; ring
  rw [e3] at e4
  rw [e4]
  push_cast
  field_simp
  ring

end PhaseRule.Connection
