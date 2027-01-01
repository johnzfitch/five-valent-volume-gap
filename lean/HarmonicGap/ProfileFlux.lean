/-
The flux of two neighbouring profiles. In polar coordinates `z = ρ sin θ`, `w = ρ cos θ` an explicit quadratic form `NL` in `S, D, P, Q`
satisfies `ρ ∂_ρ(NL/ρ⁶) + ∂_θ(NG/ρ⁶) = 4(k + 1) S D/ρ²`, and `NG` vanishes on both walls. So the integral of `NL/ρ⁶` over the quarter
circle has the logarithmic derivative `4(k + 1) ∫ S D dθ/ρ²`. It tends to `π/2` at `ρ = 0` and to `0` at infinity.
-/
import HarmonicGap.ProfileSystem

namespace HarmonicGap.Flux

open MeasureTheory Set intervalIntegral Param Laguerre _root_.HarmonicGap.System

/-- The radial component. -/
noncomputable def NL (k : ℕ) (z w : ℝ) : ℝ :=
  Dl k z w ^ 2 * (2 * w ^ 4 + 5 * w ^ 2 * z ^ 2 - z ^ 4) / 2 + Dl k z w * Pp k z w * z * (z ^ 2 - 3 * w ^ 2) / 4 +
    Sg k z w ^ 2 * (2 * z ^ 4 + 5 * w ^ 2 * z ^ 2 - w ^ 4) / 2 + Sg k z w * Dl k z w * (z ^ 2 - w ^ 2) +
    Sg k z w * Qq k z w * w * (3 * z ^ 2 - w ^ 2) / 4

/-- The angular component. -/
noncomputable def NG (k : ℕ) (z w : ℝ) : ℝ :=
  Dl k z w ^ 2 * w * z * (5 * w ^ 2 + z ^ 2) / 2 + Dl k z w * Pp k z w * w * (z ^ 2 - 3 * w ^ 2) / 4 -
    Sg k z w ^ 2 * w * z * (w ^ 2 + 5 * z ^ 2) / 2 - 4 * Sg k z w * Dl k z w * z * w -
    Sg k z w * Qq k z w * z * (3 * z ^ 2 - w ^ 2) / 4

/-- The derivative of a quadratic form of this kind along a curve; `F` is the form in the variables `S, D, P, Q, z, w`. -/
noncomputable def dNL (k : ℕ) (z w z' w' : ℝ) : ℝ :=
  let S := Sg k z w
  let D := Dl k z w
  let P := Pp k z w
  let Q := Qq k z w
  let l := 4 * (2 * k + 2 - z ^ 2 + w ^ 2)
  let S' := P * z' + 2 * w * D * w'
  let D' := -(2 * z * S) * z' + Q * w'
  let P' := (2 * w * Q - 2 * D - l * S) * z' + -(4 * z * w * S) * w'
  let Q' := -(4 * z * w * D) * z' + (-(2 * z * P) + 2 * S + l * D) * w'
  D * D' * (2 * w ^ 4 + 5 * w ^ 2 * z ^ 2 - z ^ 4) + D ^ 2 * (4 * w ^ 3 * w' + 5 * w * w' * z ^ 2 + 5 * w ^ 2 * z * z' - 2 * z ^ 3 * z') +
    ((D' * P + D * P') * z * (z ^ 2 - 3 * w ^ 2) + D * P * (z' * (3 * z ^ 2 - 3 * w ^ 2) - 6 * z * w * w')) / 4 +
    S * S' * (2 * z ^ 4 + 5 * w ^ 2 * z ^ 2 - w ^ 4) + S ^ 2 * (4 * z ^ 3 * z' + 5 * w * w' * z ^ 2 + 5 * w ^ 2 * z * z' - 2 * w ^ 3 * w') +
    (S' * D + S * D') * (z ^ 2 - w ^ 2) + S * D * (2 * z * z' - 2 * w * w') +
    ((S' * Q + S * Q') * w * (3 * z ^ 2 - w ^ 2) + S * Q * (w' * (3 * z ^ 2 - 3 * w ^ 2) + 6 * w * z * z')) / 4

section

variable (k : ℕ) {z w : ℝ → ℝ} {z' w' t : ℝ} (hz : HasDerivAt z z' t) (hw : HasDerivAt w w' t)

include hz hw

theorem hasDerivAt_NL : HasDerivAt (fun t => NL k (z t) (w t)) (dNL k (z t) (w t) z' w') t := by
  have hS := hasDerivAt_Sg k hz hw
  have hD := hasDerivAt_Dl k hz hw
  have hP := hasDerivAt_Pp k hz hw
  have hQ := hasDerivAt_Qq k hz hw
  refine (((((((hD.pow 2).mul ((((hw.pow 4).const_mul 2).add (((hw.pow 2).const_mul 5).mul (hz.pow 2))).sub (hz.pow 4))).div_const 2).add
    ((((hD.mul hP).mul hz).mul ((hz.pow 2).sub ((hw.pow 2).const_mul 3))).div_const 4)).add
    (((hS.pow 2).mul ((((hz.pow 4).const_mul 2).add (((hw.pow 2).const_mul 5).mul (hz.pow 2))).sub (hw.pow 4))).div_const 2)).add
    ((hS.mul hD).mul ((hz.pow 2).sub (hw.pow 2)))).add
    ((((hS.mul hQ).mul hw).mul (((hz.pow 2).const_mul 3).sub (hw.pow 2))).div_const 4)).congr_deriv ?_
  simp only [dNL, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  ring

/-- Along the circle the derivative of the angular component closes the identity. -/
theorem hasDerivAt_NG (h1 : z' = w t) (h2 : w' = -z t) : HasDerivAt (fun t => NG k (z t) (w t))
    (4 * (k + 1) * (z t ^ 2 + w t ^ 2) ^ 2 * (Sg k (z t) (w t) * Dl k (z t) (w t)) + 6 * NL k (z t) (w t) -
      dNL k (z t) (w t) (z t) (w t)) t := by
  have hS := hasDerivAt_Sg k hz hw
  have hD := hasDerivAt_Dl k hz hw
  have hP := hasDerivAt_Pp k hz hw
  have hQ := hasDerivAt_Qq k hz hw
  refine (((((((hD.pow 2).mul hw).mul hz).mul (((hw.pow 2).const_mul 5).add (hz.pow 2))).div_const 2).add
    ((((hD.mul hP).mul hw).mul ((hz.pow 2).sub ((hw.pow 2).const_mul 3))).div_const 4)).sub
    (((((hS.pow 2).mul hw).mul hz).mul ((hw.pow 2).add ((hz.pow 2).const_mul 5))).div_const 2) |>.sub
    ((((hS.const_mul 4).mul hD).mul hz).mul hw) |>.sub
    ((((hS.mul hQ).mul hz).mul (((hz.pow 2).const_mul 3).sub (hw.pow 2))).div_const 4)).congr_deriv ?_
  simp only [dNL, NL, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  subst h1 h2
  ring

end

theorem NG_zero_left (k : ℕ) (w : ℝ) : NG k 0 w = 0 := by simp [NG, Sg, Dl]
theorem NG_zero_right (k : ℕ) (z : ℝ) : NG k z 0 = 0 := by simp [NG, Qq, S]

theorem continuous_NL (k : ℕ) : Continuous fun p : ℝ × ℝ => NL k p.1 p.2 := by
  have := continuous_Sg k
  have := continuous_Dl k
  have := continuous_Pp k
  have := continuous_Qq k
  unfold NL; fun_prop

theorem continuous_dNL (k : ℕ) : Continuous fun p : ℝ × ℝ => dNL k p.1 p.2 p.1 p.2 := by
  have := continuous_Sg k
  have := continuous_Dl k
  have := continuous_Pp k
  have := continuous_Qq k
  unfold dNL; fun_prop

/-- `∫ S D dθ` over the quarter circle. -/
noncomputable def cross (k : ℕ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi / 2, Sg k (r * Real.sin t) (r * Real.cos t) * Dl k (r * Real.sin t) (r * Real.cos t)

/-- The flux through the quarter circle. -/
noncomputable def flux (k : ℕ) (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..Real.pi / 2, NL k (r * Real.sin t) (r * Real.cos t) / r ^ 6

theorem hasDerivAt_flux_exp (k : ℕ) (u : ℝ) :
    HasDerivAt (fun u => flux k (Real.exp u)) (4 * (k + 1) * (cross k (Real.exp u) / Real.exp u ^ 2)) u := by
  have hp : Continuous fun p : ℝ × ℝ => (Real.exp p.1 * Real.sin p.2, Real.exp p.1 * Real.cos p.2) := by fun_prop
  have hN := (continuous_NL k).comp hp
  have hd := (continuous_dNL k).comp hp
  simp only [Function.comp_def] at hN hd
  have hne (u : ℝ) : Real.exp u ^ 6 ≠ 0 := (pow_pos (Real.exp_pos u) 6).ne'
  have h1 := Param.hasDerivAt_integral
    (F := fun u t => NL k (Real.exp u * Real.sin t) (Real.exp u * Real.cos t) / Real.exp u ^ 6)
    (F' := fun u t => (dNL k (Real.exp u * Real.sin t) (Real.exp u * Real.cos t) (Real.exp u * Real.sin t) (Real.exp u * Real.cos t) -
      6 * NL k (Real.exp u * Real.sin t) (Real.exp u * Real.cos t)) / Real.exp u ^ 6)
    (hN.div (by fun_prop) fun p => hne p.1) ((hd.sub (hN.const_mul 6)).div (by fun_prop) fun p => hne p.1)
    (fun u t => by
      refine ((hasDerivAt_NL k ((Real.hasDerivAt_exp u).mul_const (Real.sin t)) ((Real.hasDerivAt_exp u).mul_const (Real.cos t))).div
        ((Real.hasDerivAt_exp u).pow 6) (hne u)).congr_deriv ?_
      have := (Real.exp_pos u).ne'
      simp only [Pi.pow_apply]
      field_simp
      ring) 0 (Real.pi / 2) u
  refine h1.congr_deriv ?_
  have hr := Real.exp_pos u
  set r := Real.exp u
  have hq : Continuous fun t : ℝ => (r * Real.sin t, r * Real.cos t) := by fun_prop
  have hS := (continuous_Sg k).comp hq
  have hD := (continuous_Dl k).comp hq
  have hN' := (continuous_NL k).comp hq
  have hd' := (continuous_dNL k).comp hq
  simp only [Function.comp_def] at hS hD hN' hd'
  have h2 := integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi / 2)
    (f := fun t => NG k (r * Real.sin t) (r * Real.cos t))
    (fun t _ => hasDerivAt_NG k ((Real.hasDerivAt_sin t).const_mul r) (((Real.hasDerivAt_cos t).const_mul r)) rfl (by ring))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Real.cos_pi_div_two, Real.sin_zero, mul_zero, NG_zero_left, NG_zero_right, sub_zero] at h2
  have h3 : ∫ t in (0 : ℝ)..Real.pi / 2, (dNL k (r * Real.sin t) (r * Real.cos t) (r * Real.sin t) (r * Real.cos t) -
      6 * NL k (r * Real.sin t) (r * Real.cos t)) / r ^ 6 = 4 * (k + 1) * (cross k r / r ^ 2) - (∫ t in (0 : ℝ)..Real.pi / 2,
        (4 * (k + 1) * ((r * Real.sin t) ^ 2 + (r * Real.cos t) ^ 2) ^ 2 *
          (Sg k (r * Real.sin t) (r * Real.cos t) * Dl k (r * Real.sin t) (r * Real.cos t)) + 6 * NL k (r * Real.sin t) (r * Real.cos t) -
          dNL k (r * Real.sin t) (r * Real.cos t) (r * Real.sin t) (r * Real.cos t))) / r ^ 6 := by
    have e : 4 * (k + 1) * (cross k r / r ^ 2) = ∫ t in (0 : ℝ)..Real.pi / 2, 4 * (k + 1) / r ^ 2 *
        (Sg k (r * Real.sin t) (r * Real.cos t) * Dl k (r * Real.sin t) (r * Real.cos t)) := by
      rw [intervalIntegral.integral_const_mul, cross]; ring
    rw [e, ← intervalIntegral.integral_div, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h4 : (r * Real.sin t) ^ 2 + (r * Real.cos t) ^ 2 = r ^ 2 := by linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
    simp only [h4]
    field_simp
    ring
  rw [h3, h2, zero_div, sub_zero]

/-- The flux vanishes at infinity. -/
theorem flux_le (k : ℕ) : ∃ K : ℝ, ∀ r, 1 ≤ r → |flux k r| ≤ K / r ^ 2 := by
  obtain ⟨K, hK, h⟩ := System.bounded k
  refine ⟨20 * K ^ 2 * (Real.pi / 2), fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have := norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi / 2) (C := 20 * K ^ 2 / r ^ 2)
    (f := fun t => NL k (r * Real.sin t) (r * Real.cos t) / r ^ 6) fun t ht => by
      rw [uIoc_of_le (by positivity)] at ht
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos])
      obtain ⟨a, b, c, d⟩ := h (r * Real.sin t) (r * Real.cos t) (by positivity)
      have hz : |r * Real.sin t| ≤ r := by
        rw [abs_mul, abs_of_pos hr0]; exact mul_le_of_le_one_right hr0.le (Real.abs_sin_le_one t)
      have hw : |r * Real.cos t| ≤ r := by
        rw [abs_mul, abs_of_pos hr0]; exact mul_le_of_le_one_right hr0.le (Real.abs_cos_le_one t)
      rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r ^ 6), div_le_div_iff₀ (by positivity) (by positivity)]
      rw [NL]
      generalize Sg k (r * Real.sin t) (r * Real.cos t) = S at *
      generalize Dl k (r * Real.sin t) (r * Real.cos t) = D at *
      generalize Pp k (r * Real.sin t) (r * Real.cos t) = P at *
      generalize Qq k (r * Real.sin t) (r * Real.cos t) = Q at *
      generalize r * Real.sin t = z at *
      generalize r * Real.cos t = w at *
      have hz2 : z ^ 2 ≤ r ^ 2 := sq_le_sq' (abs_le.1 hz).1 (abs_le.1 hz).2
      have hw2 : w ^ 2 ≤ r ^ 2 := sq_le_sq' (abs_le.1 hw).1 (abs_le.1 hw).2
      have z2 := sq_nonneg z
      have w2 := sq_nonneg w
      have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
      have p1 : z ^ 2 * z ^ 2 ≤ r ^ 2 * r ^ 2 := by gcongr
      have p2 : w ^ 2 * w ^ 2 ≤ r ^ 2 * r ^ 2 := by gcongr
      have p3 : w ^ 2 * z ^ 2 ≤ r ^ 2 * r ^ 2 := by gcongr
      have p0 : 0 ≤ w ^ 2 * z ^ 2 := by positivity
      have q1 : |2 * w ^ 4 + 5 * w ^ 2 * z ^ 2 - z ^ 4| ≤ 7 * r ^ 4 := by rw [abs_le]; constructor <;> nlinarith
      have q2 : |2 * z ^ 4 + 5 * w ^ 2 * z ^ 2 - w ^ 4| ≤ 7 * r ^ 4 := by rw [abs_le]; constructor <;> nlinarith
      have q3 : |z ^ 2 - 3 * w ^ 2| ≤ 3 * r ^ 2 := by rw [abs_le]; constructor <;> nlinarith
      have q4 : |3 * z ^ 2 - w ^ 2| ≤ 3 * r ^ 2 := by rw [abs_le]; constructor <;> nlinarith
      have q5 : |z ^ 2 - w ^ 2| ≤ r ^ 2 := by rw [abs_le]; constructor <;> nlinarith
      have t1 : |D ^ 2 * (2 * w ^ 4 + 5 * w ^ 2 * z ^ 2 - z ^ 4) / 2| ≤ K ^ 2 * (7 * r ^ 4) / 2 := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr
      have t2 : |D * P * z * (z ^ 2 - 3 * w ^ 2) / 4| ≤ K * K * r * (3 * r ^ 2) / 4 := by
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; gcongr
      have t3 : |S ^ 2 * (2 * z ^ 4 + 5 * w ^ 2 * z ^ 2 - w ^ 4) / 2| ≤ K ^ 2 * (7 * r ^ 4) / 2 := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr
      have t4 : |S * D * (z ^ 2 - w ^ 2)| ≤ K * K * r ^ 2 := by rw [abs_mul, abs_mul]; gcongr
      have t5 : |S * Q * w * (3 * z ^ 2 - w ^ 2) / 4| ≤ K * K * r * (3 * r ^ 2) / 4 := by
        rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; gcongr
      have e1 : r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ hr (by norm_num)
      have e2 : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr (by norm_num)
      have f1 := mul_le_mul_of_nonneg_left e1 (sq_nonneg K)
      have f2 := mul_le_mul_of_nonneg_left e2 (sq_nonneg K)
      have f3 : 0 ≤ K ^ 2 * r ^ 4 := by positivity
      calc _ ≤ 20 * K ^ 2 * r ^ 4 * r ^ 2 := by
            gcongr
            refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)) t5).trans ?_)
            linarith
        _ = _ := by ring
  rw [sub_zero, abs_of_pos (by positivity : 0 < Real.pi / 2)] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end HarmonicGap.Flux
