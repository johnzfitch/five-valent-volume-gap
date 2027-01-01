/-
"Two Reflections at Fixed Common Spin", the high end: the integral of `(2 + (x² + y²)/2)^(-z)` over the plane and an integrable bound (`CAP.md`, Section 3, the number `α`).
-/
import Mathlib

namespace TwoReflections.Right.Peak

open Complex MeasureTheory Set Filter Topology

/-- The bound for the dominated convergence. -/
noncomputable def dom (v : ℝ × ℝ) : ℝ := (1 + ‖v.1‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) * (1 + ‖v.2‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)

theorem integrable_dom : Integrable dom := by
  have h : Integrable fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  exact h.mul_prod h

/-- `(1+y²)^(-1/2) (1+x²+y²)^(-1)` is below the bound. -/
theorem le_dom (x y : ℝ) : (1 + y ^ 2) ^ (-(1 / 2) : ℝ) * (1 + x ^ 2 + y ^ 2)⁻¹ ≤ dom (x, y) := by
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < 1 + y ^ 2 := by positivity
  have hP : 0 < 1 + x ^ 2 + y ^ 2 := by positivity
  have e : (1 + x ^ 2 + y ^ 2)⁻¹ = (1 + x ^ 2 + y ^ 2) ^ (-(3 / 4) : ℝ) * (1 + x ^ 2 + y ^ 2) ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_add hP, ← Real.rpow_neg_one]; norm_num
  have h1 : (1 + x ^ 2 + y ^ 2) ^ (-(3 / 4) : ℝ) ≤ (1 + x ^ 2) ^ (-(3 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos hx (by nlinarith) (by norm_num)
  have h2 : (1 + x ^ 2 + y ^ 2) ^ (-(1 / 4) : ℝ) ≤ (1 + y ^ 2) ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos hy (by nlinarith) (by norm_num)
  have e2 : (1 + y ^ 2) ^ (-(3 / 2 : ℝ) / 2) = (1 + y ^ 2) ^ (-(1 / 2) : ℝ) * (1 + y ^ 2) ^ (-(1 / 4) : ℝ) := by rw [← Real.rpow_add hy]; norm_num
  rw [dom, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, e2, e, show (-(3 / 2 : ℝ) / 2) = -(3 / 4) by norm_num]
  have p1 : 0 ≤ (1 + y ^ 2) ^ (-(1 / 2) : ℝ) := by positivity
  calc _ ≤ (1 + y ^ 2) ^ (-(1 / 2) : ℝ) * ((1 + x ^ 2) ^ (-(3 / 4) : ℝ) * (1 + y ^ 2) ^ (-(1 / 4) : ℝ)) := by gcongr
    _ = _ := by ring

/-- The radial integral. -/
theorem radial {z : ℂ} (hz : 1 < z.re) : ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * ((2 + ρ ^ 2 / 2 : ℝ) : ℂ) ^ (-z) = 2 ^ (1 - z) / (z - 1) := by
  have hz1 : z - 1 ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at hz; simp at hz
  have hz2 : 1 - z ≠ 0 := fun h => hz1 (by linear_combination -h)
  have hpos : ∀ ρ : ℝ, 0 < 2 + ρ ^ 2 / 2 := fun ρ => by positivity
  have hd : ∀ ρ : ℝ, HasDerivAt (fun ρ : ℝ => ((2 + ρ ^ 2 / 2 : ℝ) : ℂ) ^ (1 - z) / (1 - z)) ((ρ : ℂ) * ((2 + ρ ^ 2 / 2 : ℝ) : ℂ) ^ (-z)) ρ := fun ρ => by
    have h1 : HasDerivAt (fun ρ : ℝ => 2 + ρ ^ 2 / 2) ρ ρ := by
      refine (((hasDerivAt_id ρ).pow 2).div_const 2 |>.const_add 2).congr_deriv ?_
      simp
    have h2 := (HasDerivAt.comp ρ ((hasDerivAt_id ((2 + ρ ^ 2 / 2 : ℝ) : ℂ)).cpow_const (c := 1 - z)
      (ofReal_mem_slitPlane.2 (hpos ρ))) h1.ofReal_comp).div_const (1 - z)
    refine h2.congr_deriv ?_
    rw [show 1 - z - 1 = -z by ring]; simp only [id_eq]; field_simp
  have hnorm : ∀ ρ : ℝ, 0 < ρ → ‖(ρ : ℂ) * ((2 + ρ ^ 2 / 2 : ℝ) : ℂ) ^ (-z)‖ = ρ * (2 + ρ ^ 2 / 2) ^ (-z.re) := fun ρ hρ => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le, norm_cpow_eq_rpow_re_of_pos (hpos ρ), neg_re]
  have hinf : Tendsto (fun ρ : ℝ => 2 + ρ ^ 2 / 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)
  have hint : IntegrableOn (fun ρ : ℝ => (ρ : ℂ) * ((2 + ρ ^ 2 / 2 : ℝ) : ℂ) ^ (-z)) (Ioi 0) := by
    have hdr : ∀ ρ : ℝ, HasDerivAt (fun ρ : ℝ => (2 + ρ ^ 2 / 2) ^ (1 - z.re) / (1 - z.re)) (ρ * (2 + ρ ^ 2 / 2) ^ (-z.re)) ρ := fun ρ => by
      have h1 : HasDerivAt (fun ρ : ℝ => 2 + ρ ^ 2 / 2) ρ ρ := by
        refine (((hasDerivAt_id ρ).pow 2).div_const 2 |>.const_add 2).congr_deriv ?_
        simp
      refine ((h1.rpow_const (p := 1 - z.re) (Or.inl (hpos ρ).ne')).div_const (1 - z.re)).congr_deriv ?_
      have : 1 - z.re ≠ 0 := by linarith
      rw [show 1 - z.re - 1 = -z.re by ring]; field_simp
    have hr : IntegrableOn (fun ρ : ℝ => ρ * (2 + ρ ^ 2 / 2) ^ (-z.re)) (Ioi 0) := by
      refine integrableOn_Ioi_deriv_of_nonneg' (l := 0) (fun ρ _ => hdr ρ) (fun ρ hρ => mul_nonneg (le_of_lt hρ) (Real.rpow_nonneg (hpos ρ).le _)) ?_
      have := ((tendsto_rpow_neg_atTop (show 0 < z.re - 1 by linarith)).comp hinf).div_const (1 - z.re)
      rw [zero_div] at this
      refine this.congr fun ρ => ?_
      simp only [Function.comp]; rw [neg_sub]
    refine Integrable.mono' hr ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ => (hnorm ρ hρ).le)
    refine (Continuous.mul continuous_ofReal ?_).aestronglyMeasurable
    exact Continuous.cpow (by fun_prop) continuous_const fun ρ => ofReal_mem_slitPlane.2 (hpos ρ)
  have hlim : Tendsto (fun ρ : ℝ => ((2 + ρ ^ 2 / 2 : ℝ) : ℂ) ^ (1 - z) / (1 - z)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := ((tendsto_rpow_neg_atTop (show 0 < z.re - 1 by linarith)).comp hinf).div_const ‖1 - z‖
    rw [zero_div] at this
    refine this.congr fun ρ => ?_
    simp only [Function.comp]
    rw [norm_div, norm_cpow_eq_rpow_re_of_pos (hpos ρ), sub_re, one_re, neg_sub]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun ρ _ => hd ρ) hint hlim, zero_sub]
  rw [show ((2 + (0 : ℝ) ^ 2 / 2 : ℝ) : ℂ) = 2 by push_cast; ring]
  field_simp
  ring

/-- The integral over the plane. -/
theorem plane {z : ℂ} (hz : 1 < z.re) : ∫ v : ℝ × ℝ, ((2 + (v.1 ^ 2 + v.2 ^ 2) / 2 : ℝ) : ℂ) ^ (-z) = 2 * Real.pi * (2 ^ (1 - z) / (z - 1)) := by
  rw [← integral_comp_polarCoord_symm, ← radial hz, polarCoord_target, setIntegral_prod_smul_aux hz]
where
  setIntegral_prod_smul_aux {z : ℂ} (hz : 1 < z.re) :
    ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 • ((2 + ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) / 2 : ℝ) : ℂ) ^ (-z) =
      2 * Real.pi * ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) * ((2 + ρ ^ 2 / 2 : ℝ) : ℂ) ^ (-z) := by
    have e : ∀ p : ℝ × ℝ, p.1 • ((2 + ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) / 2 : ℝ) : ℂ) ^ (-z) =
        ((p.1 : ℂ) * ((2 + p.1 ^ 2 / 2 : ℝ) : ℂ) ^ (-z)) * (fun _ : ℝ => (1 : ℂ)) p.2 := fun p => by
      rw [polarCoord_symm_apply]
      simp only [mul_one]
      rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 by rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one], real_smul]
    simp only [e]
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun ρ : ℝ => (ρ : ℂ) * ((2 + ρ ^ 2 / 2 : ℝ) : ℂ) ^ (-z)) (fun _ => (1 : ℂ))]
    rw [integral_const, mul_comm]
    congr 1
    simp only [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, real_smul, mul_one]
    rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; push_cast; ring

end TwoReflections.Right.Peak
