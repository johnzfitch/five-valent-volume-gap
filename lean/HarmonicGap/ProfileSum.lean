/-
The difference of the masses of two neighbouring profiles: `∫₀^∞ (A_k - A_(k+1)) dU/U = 1/(k + 1)`, and the sum, a harmonic number.
-/
import HarmonicGap.ProfileFlux

namespace HarmonicGap.Sum

open MeasureTheory Set intervalIntegral Param Laguerre _root_.HarmonicGap.System Flux Equation Decay Filter
open scoped Topology

/-- `(φ_(k+1)(a) - φ_k(a))/a`. -/
noncomputable def quot (k : ℕ) : ℝ → ℝ := dslope (del k) 0

theorem del_eq (k : ℕ) (a : ℝ) : del k a = a * quot k a := by
  have := sub_smul_dslope (del k) 0 a
  rw [del_zero, sub_zero, sub_zero, smul_eq_mul] at this
  exact this.symm

theorem quot_zero (k : ℕ) : quot k 0 = -2 := by
  rw [quot, dslope_same, (hasDerivAt_del k 0).deriv, npsi, psi_zero]

theorem continuous_quot (k : ℕ) : Continuous (quot k) := by
  rw [continuous_iff_continuousAt]
  intro a
  rcases eq_or_ne a 0 with rfl | h
  · exact continuousAt_dslope_same.2 (hasDerivAt_del k 0).differentiableAt
  · exact (continuousAt_dslope_of_ne h).2 (continuous_del k).continuousAt

theorem C_del (k n : ℕ) (z w : ℝ) : C (del k) n z w = z ^ 2 * (C (quot k) n z w - C (quot k) (n + 2) z w) := by
  have h := continuous_quot k
  rw [C, C, C, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [del_eq]
  ring

theorem S_del (k n : ℕ) (z w : ℝ) : S (del k) n z w = z ^ 2 * (S (quot k) n z w - S (quot k) (n + 2) z w) := by
  have h := continuous_quot k
  rw [S, S, S, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [del_eq]
  ring

/-- The flux density without the removable singularity at the origin. -/
noncomputable def reg (k : ℕ) (r t : ℝ) : ℝ :=
  let s := Real.sin t
  let c := Real.cos t
  let A := C (psi k) 0 (r * s) (r * c)
  let E := C (quot k) 0 (r * s) (r * c) - C (quot k) 2 (r * s) (r * c)
  let J := S (quot k) 1 (r * s) (r * c) - S (quot k) 3 (r * s) (r * c)
  let P := Pp k (r * s) (r * c)
  r ^ 4 * s ^ 6 * E ^ 2 * (2 * c ^ 4 + 5 * c ^ 2 * s ^ 2 - s ^ 4) / 2 + s ^ 4 * E * P * (s ^ 2 - 3 * c ^ 2) / 4 +
    s ^ 2 * A ^ 2 * (2 * s ^ 4 + 5 * c ^ 2 * s ^ 2 - c ^ 4) / 2 + s ^ 4 * A * E * (s ^ 2 - c ^ 2) -
    r ^ 2 * s ^ 5 * c * A * J * (3 * s ^ 2 - c ^ 2) / 2

theorem reg_eq (k : ℕ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) : NL k (r * Real.sin t) (r * Real.cos t) / r ^ 6 = reg k r t := by
  rw [NL, Dl, Sg, Qq, C_del, S_del, reg]
  field_simp
  ring

theorem continuous_reg (k : ℕ) : Continuous fun p : ℝ × ℝ => reg k p.1 p.2 := by
  have hp : Continuous fun p : ℝ × ℝ => (p.1 * Real.sin p.2, p.1 * Real.cos p.2) := by fun_prop
  have h1 := (continuous_C (continuous_psi k) 0).comp hp
  have h2 := (continuous_C (continuous_quot k) 0).comp hp
  have h3 := (continuous_C (continuous_quot k) 2).comp hp
  have h4 := (continuous_S (continuous_quot k) 1).comp hp
  have h5 := (continuous_S (continuous_quot k) 3).comp hp
  have h6 := (continuous_Pp k).comp hp
  simp only [Function.comp_def] at h1 h2 h3 h4 h5 h6
  simp only [reg]
  fun_prop

noncomputable def fluxr (k : ℕ) (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..Real.pi / 2, reg k r t

theorem flux_eq (k : ℕ) {r : ℝ} (hr : r ≠ 0) : flux k r = fluxr k r :=
  intervalIntegral.integral_congr fun t _ => reg_eq k hr t

theorem continuous_fluxr (k : ℕ) : Continuous (fluxr k) :=
  continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := reg k) (continuous_reg k) 0 _

theorem C_zero (f : ℝ → ℝ) (n : ℕ) : C f n 0 0 = f 0 / (n + 1) := by
  simp [C, integral_pow]
  ring

/-- The flux at the origin. -/
theorem fluxr_zero (k : ℕ) : fluxr k 0 = Real.pi / 2 := by
  have h (t : ℝ) : HasDerivAt (fun t => t + Real.sin t * Real.cos t * (-1 - 4 / 3 * Real.sin t ^ 2 + 8 / 3 * Real.sin t ^ 4)) (reg k 0 t) t := by
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    refine ((hasDerivAt_id t).add ((hs.mul hc).mul ((((hs.pow 2).const_mul (4 / 3)).const_sub (-1)).add
      ((hs.pow 4).const_mul (8 / 3))))).congr_deriv ?_
    simp only [reg, zero_mul, C_zero, Pp, psi_zero, quot_zero, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, mul_zero, Real.cos_zero]
    have h2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
    have h4 : Real.cos t ^ 4 = (1 - Real.sin t ^ 2) ^ 2 := by rw [← h2]; ring
    push_cast
    ring_nf
    rw [h4, h2]
    ring
  rw [fluxr, integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (((continuous_reg k).comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t))).intervalIntegrable _ _)]
  simp

/-- The mass as an integral over the quarter circle of radius `√(U/2)`. -/
theorem mass_eq (k : ℕ) {U : ℝ} (hU : 0 < U) : mass k U = 8 / (Real.pi * U) * ∫ t in (0 : ℝ)..Real.pi / 2,
    (√(U / 2) * Real.sin t * C (phi k) 0 (√(U / 2) * Real.sin t) (√(U / 2) * Real.cos t)) ^ 2 := by
  have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := Real.pi / 2)
    (f := fun t => ext k U (-Real.cos t) ^ 2) (c := 2)
  rw [mul_zero, mul_div_cancel₀ _ (two_ne_zero)] at h
  rw [mass_eq_ext k hU.le, ← h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by positivity)] at ht
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos]) ht.2
  have e1 : √U * √((1 + -Real.cos (2 * t)) / 4) = √(U / 2) * Real.sin t := by
    rw [show (1 + -Real.cos (2 * t)) / 4 = 1 / 2 * Real.sin t ^ 2 by rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq t],
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hs, ← mul_assoc, ← Real.sqrt_mul hU.le]
    ring_nf
  have e2 : √U * √((1 - -Real.cos (2 * t)) / 4) = √(U / 2) * Real.cos t := by
    rw [show (1 - -Real.cos (2 * t)) / 4 = 1 / 2 * Real.cos t ^ 2 by rw [Real.cos_two_mul]; ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hc, ← mul_assoc, ← Real.sqrt_mul hU.le]
    ring_nf
  have hpi := Real.pi_pos
  simp only [Equation.ext, e1, e2]
  have e3 : √((1 + -Real.cos (2 * t)) / 4) ^ 2 = 1 / 2 * Real.sin t ^ 2 := by
    rw [Real.sq_sqrt (by linarith [Real.cos_le_one (2 * t)]), Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq t]
  rw [mul_pow, mul_pow, e3, mul_pow, mul_pow, div_pow, Real.sq_sqrt hpi.le, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem C_add (k n : ℕ) (z w : ℝ) : C (psi k) n z w = C (phi (k + 1)) n z w + C (phi k) n z w := by
  have h1 := continuous_phi k
  have h2 := continuous_phi (k + 1)
  rw [C, C, C, ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [psi]
  ring

theorem C_sub (k n : ℕ) (z w : ℝ) : C (del k) n z w = C (phi (k + 1)) n z w - C (phi k) n z w := by
  have h1 := continuous_phi k
  have h2 := continuous_phi (k + 1)
  rw [C, C, C, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [del]
  ring

theorem mass_sub_succ (k : ℕ) {U : ℝ} (hU : 0 < U) : mass k U - mass (k + 1) U = -(8 / (Real.pi * U) * cross k √(U / 2)) := by
  have hp : Continuous fun t : ℝ => (√(U / 2) * Real.sin t, √(U / 2) * Real.cos t) := by fun_prop
  have h1 := (continuous_C (continuous_phi k) 0).comp hp
  have h2 := (continuous_C (continuous_phi (k + 1)) 0).comp hp
  simp only [Function.comp_def] at h1 h2
  rw [mass_eq k hU, mass_eq (k + 1) hU, ← mul_sub, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← mul_neg, cross, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Sg, Dl, C_add, C_sub]
  ring

theorem hasDerivAt_fluxr (k : ℕ) {U : ℝ} (hU : 0 < U) : HasDerivAt (fun U => fluxr k √(U / 2))
    (-(Real.pi / 2 * (k + 1)) * ((mass k U - mass (k + 1) U) / U)) U := by
  have he {U : ℝ} (hU : 0 < U) : Real.exp (1 / 2 * Real.log (U / 2)) = √(U / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), mul_comm]
  have h1 : HasDerivAt (fun U : ℝ => 1 / 2 * Real.log (U / 2)) (1 / (2 * U)) U := by
    refine (((hasDerivAt_id U).div_const 2).log (by simp only [id]; positivity)).const_mul (1 / 2) |>.congr_deriv ?_
    simp only [id]
    field_simp
  have h2 := (hasDerivAt_flux_exp k (1 / 2 * Real.log (U / 2))).comp U h1
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hU] with V hV
    have : √(V / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    simp only [Function.comp_apply, he hV, flux_eq k this]
  · rw [he hU, mass_sub_succ k hU, Real.sq_sqrt (by positivity)]
    have := Real.pi_pos
    field_simp
    ring

theorem tendsto_fluxr (k : ℕ) : Tendsto (fun U : ℝ => fluxr k √(U / 2)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := flux_le k
  have h : Tendsto (fun U : ℝ => K * 2 * U⁻¹) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.const_mul (K * 2)
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 2] with U hU
  have h1 : 1 ≤ √(U / 2) := Real.one_le_sqrt.2 (by linarith)
  have := hK _ h1
  rw [flux_eq k (by linarith), Real.sq_sqrt (by linarith)] at this
  refine this.trans (le_of_eq ?_)
  field_simp

theorem integrable_succ (k : ℕ) : IntegrableOn (fun U => (mass k U - mass (k + 1) U) / U) (Ioi 0) := by
  refine ((Decay.integrable (k + 1)).sub (Decay.integrable k)).congr (.of_forall fun U => ?_)
  simp only [Pi.sub_apply]
  ring

/-- **The step**: `I_(k+1) - I_k = 1/(k + 1)`. -/
theorem integral_succ (k : ℕ) : ∫ U in Ioi (0 : ℝ), (mass k U - mass (k + 1) U) / U = 1 / ((k : ℝ) + 1) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    ((continuous_fluxr k).comp (by fun_prop : Continuous fun U : ℝ => √(U / 2))).continuousWithinAt
    (fun U hU => hasDerivAt_fluxr k hU) ((integrable_succ k).const_mul _) (tendsto_fluxr k)
  rw [MeasureTheory.integral_const_mul] at h
  simp only [Function.comp_apply, zero_div, Real.sqrt_zero, fluxr_zero] at h
  have hpi := Real.pi_pos
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [eq_div_iff hk.ne']
  have : Real.pi / 2 * ((∫ U in Ioi (0 : ℝ), (mass k U - mass (k + 1) U) / U) * (k + 1)) = Real.pi / 2 * 1 := by linarith
  exact mul_left_cancel₀ (by positivity) this

theorem integral_eq (k : ℕ) : ∫ U in Ioi (0 : ℝ), (mass 0 U - mass k U) / U = ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, ← integral_succ k, ← MeasureTheory.integral_add (Decay.integrable k) (integrable_succ k)]
    refine integral_congr_ae (.of_forall fun U => ?_)
    ring

end HarmonicGap.Sum
