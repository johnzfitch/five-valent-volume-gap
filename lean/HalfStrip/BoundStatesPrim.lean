/-
The kernel `cosh^{-μ}` of `d/dx + μ tanh x`, and the solution in the class `D` of `-g' + μ tanh x g = f` for `f` orthogonal to it.
See section 1 of `CORNER.md`.
-/
import HalfStrip.BoundStatesDecay

namespace HalfStrip.BoundStates

open MeasureTheory Set
open scoped ContDiff

theorem w_eq (x : ℝ) : w x = Real.cosh x ^ (-(1 / 2) : ℝ) := by
  rw [w, Real.sqrt_eq_rpow, Real.rpow_neg (Real.cosh_pos x).le]

theorem contDiff_cosh_rpow (p : ℝ) : ContDiff ℝ ∞ fun x => Real.cosh x ^ p :=
  Real.contDiff_cosh.rpow_const_of_ne fun x => (Real.cosh_pos x).ne'

theorem hasDerivAt_cosh_rpow (p x : ℝ) : HasDerivAt (fun x => Real.cosh x ^ p) (p * (Real.tanh x * Real.cosh x ^ p)) x := by
  have h := (Real.hasDerivAt_cosh x).rpow_const (p := p) (Or.inl (Real.cosh_pos x).ne')
  convert h using 1
  have h0 := Real.cosh_pos x
  rw [Real.rpow_sub_one h0.ne', Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- `cosh^{-μ}` is in the class for `μ ≥ 1/2`. -/
theorem cosh_rpow_mem {μ : ℝ} (hμ : 1 / 2 ≤ μ) : (fun x => Real.cosh x ^ (-μ)) ∈ D := by
  refine mem_D_of_ode (k := 0) (c := -μ) D.zero_mem (contDiff_cosh_rpow _) ⟨1, fun x => ?_⟩ fun x => ?_
  · rw [abs_of_pos (Real.rpow_pos_of_pos (Real.cosh_pos x) _), one_mul, w_eq]
    exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_cosh x) (by linarith)
  · simpa using hasDerivAt_cosh_rpow (-μ) x

/-- For `0 ≤ x ≤ t` and `p ≥ 1`, the function `cosh^{-p}` decays at least like `exp`. -/
theorem cosh_rpow_decay {p x t : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (ht : x ≤ t) :
    Real.cosh t ^ (-p) ≤ 2 * Real.cosh x ^ (-p) * Real.exp x * Real.exp (-t) := by
  have h0 := Real.cosh_pos x
  have h1 := Real.cosh_pos t
  have hr : Real.cosh x / Real.cosh t ≤ 1 := by
    rw [div_le_one h1, Real.cosh_le_cosh, abs_of_nonneg hx, abs_of_nonneg (hx.trans ht)]
    exact ht
  have h2 := Real.rpow_le_rpow_of_exponent_ge (div_pos h0 h1) hr hp
  rw [Real.rpow_one, Real.div_rpow h0.le h1.le] at h2
  have h3 : Real.cosh x / Real.cosh t ≤ 2 * Real.exp x * Real.exp (-t) := by
    rw [div_le_iff₀ h1]
    have e1 : Real.cosh x ≤ Real.exp x := by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.2 (by linarith : -x ≤ x)]
    have e2 : 1 ≤ 2 * Real.exp (-t) * Real.cosh t := by
      have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      rw [Real.cosh_eq]; nlinarith [mul_pos (Real.exp_pos (-t)) (Real.exp_pos (-t))]
    nlinarith [Real.exp_pos x]
  have h4 := h2.trans h3
  have p0 := Real.rpow_pos_of_pos h0 p
  have p1 := Real.rpow_pos_of_pos h1 p
  rw [div_le_iff₀ p1] at h4
  rw [Real.rpow_neg h0.le, Real.rpow_neg h1.le, inv_le_iff_one_le_mul₀ p1]
  calc (1 : ℝ) = (Real.cosh x ^ p)⁻¹ * Real.cosh x ^ p := (inv_mul_cancel₀ p0.ne').symm
    _ ≤ (Real.cosh x ^ p)⁻¹ * (2 * Real.exp x * Real.exp (-t) * Real.cosh t ^ p) := mul_le_mul_of_nonneg_left h4 (inv_pos.2 p0).le
    _ = _ := by ring

theorem tail_bound {k : ℝ → ℝ} {C p x : ℝ} (hp : 1 ≤ p) (hk : ∀ t, |k t| ≤ C * Real.cosh t ^ (-p)) (hx : 0 ≤ x) :
    |∫ t in Ioi x, k t| ≤ 2 * C * Real.cosh x ^ (-p) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hk 0)
  have h := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi x)) (f := k)
    (g := fun t => C * (2 * Real.cosh x ^ (-p) * Real.exp x) * Real.exp (-t))
    ((integrableOn_exp_neg_Ioi x).const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => (hk t).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (cosh_rpow_decay hp hx (le_of_lt ht)) hC)))
  rw [integral_const_mul, integral_exp_neg_Ioi, Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  linear_combination 2 * C * Real.cosh x ^ (-p) * this

/-- The primitive from `-∞` of a function with integral zero that is `O(cosh^{-p})` is `O(cosh^{-p})`. -/
theorem primitive_bound {k : ℝ → ℝ} {C p : ℝ} (hp : 1 ≤ p) (hk : ∀ t, |k t| ≤ C * Real.cosh t ^ (-p)) (hi : Integrable k)
    (h0 : ∫ t, k t = 0) (x : ℝ) : |∫ t in Iic x, k t| ≤ 2 * C * Real.cosh x ^ (-p) := by
  rcases le_total 0 x with hx | hx
  · have h := intervalIntegral.integral_Iic_add_Ioi (b := x) hi.integrableOn hi.integrableOn
    rw [h0] at h
    rw [eq_neg_of_add_eq_zero_left h, abs_neg]
    exact tail_bound hp hk hx
  · have h := integral_comp_neg_Iic x fun t => k (-t)
    simp only [neg_neg] at h
    rw [h, ← Real.cosh_neg x]
    exact tail_bound hp (fun t => by simpa using hk (-t)) (by linarith)

theorem hasDerivAt_primitive {k : ℝ → ℝ} (hk : Continuous k) (hi : Integrable k) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in Iic x, k t) (k x) x := by
  have e : (fun x => ∫ t in Iic x, k t) = fun x => (∫ t in Iic (0 : ℝ), k t) + ∫ t in (0 : ℝ)..x, k t := by
    funext x
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]; ring
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _) hk.stronglyMeasurable.stronglyMeasurableAtFilter
    hk.continuousAt).const_add _

/-- The equation `-g' + μ tanh x g = f` has a solution in the class if `f` is orthogonal to `cosh^{-μ}`. -/
theorem exists_primitive {μ : ℝ} (hμ : 1 / 2 ≤ μ) {f : ℝ → ℝ} (hf : f ∈ D) (h0 : ∫ x, f x * Real.cosh x ^ (-μ) = 0) :
    ∃ g ∈ D, ∀ x, f x = -deriv g x + μ * (Real.tanh x * g x) := by
  set k : ℝ → ℝ := fun x => f x * Real.cosh x ^ (-μ)
  have hks : ContDiff ℝ ∞ k := (hf 0).1.mul (contDiff_cosh_rpow _)
  have hi : Integrable k := D.integrable ⟨f, hf⟩ ⟨_, cosh_rpow_mem hμ⟩
  obtain ⟨C, hC⟩ := (hf 0).2
  have hkb : ∀ t, |k t| ≤ C * Real.cosh t ^ (-(μ + 1 / 2)) := fun t => by
    have hp := Real.rpow_pos_of_pos (Real.cosh_pos t) (-μ)
    rw [abs_mul, abs_of_pos hp, show -(μ + 1 / 2) = -(1 / 2) + -μ by ring, Real.rpow_add (Real.cosh_pos t), ← w_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC t) hp.le
  have hG := hasDerivAt_primitive hks.continuous hi
  have hGs : ContDiff ℝ ∞ fun x => ∫ t in Iic x, k t := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun x => (hG x).differentiableAt, by rwa [show deriv (fun x => ∫ t in Iic x, k t) = k from funext fun x => (hG x).deriv]⟩
  have hd : ∀ x, HasDerivAt (fun x => -(Real.cosh x ^ μ * ∫ t in Iic x, k t))
      (μ * (Real.tanh x * -(Real.cosh x ^ μ * ∫ t in Iic x, k t)) + ((-1 : ℝ) • f) x) x := fun x => by
    refine ((hasDerivAt_cosh_rpow μ x).mul (hG x)).neg.congr_deriv ?_
    have h1 : Real.cosh x ^ μ * Real.cosh x ^ (-μ) = 1 := by rw [← Real.rpow_add (Real.cosh_pos x)]; simp
    simp only [k, Pi.smul_apply, smul_eq_mul]
    linear_combination -f x * h1
  refine ⟨_, mem_D_of_ode (D.smul_mem (-1) hf) ((contDiff_cosh_rpow μ).mul hGs).neg ⟨2 * C, fun x => ?_⟩ hd, fun x => ?_⟩
  · have hp := Real.rpow_pos_of_pos (Real.cosh_pos x) μ
    rw [abs_neg, abs_mul, abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left (primitive_bound (by linarith) hkb hi h0 x) hp.le).trans (le_of_eq ?_)
    rw [w_eq, show (-(1 / 2) : ℝ) = μ + -(μ + 1 / 2) by ring, Real.rpow_add (Real.cosh_pos x)]
    ring
  · rw [(hd x).deriv]
    simp

end HalfStrip.BoundStates
