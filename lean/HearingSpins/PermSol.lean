/-
For Proposition 4.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the transform of a solution for `(u, v, k)` is a solution for `(u, k, v)`, and
if the transform is not zero for some solution, the two traces agree.
-/
import HearingSpins.PermInt

namespace HearingSpins.Perm

open Complex Filter Topology Set MeasureTheory PhaseRule PhaseRule.Connection

noncomputable def pA (u v : ℝ) : ℂ := -1 / 4 - (u + v) / 4
noncomputable def pB (u v : ℝ) : ℂ := -1 / 4 + (u - v) / 4

/-- The transform that exchanges `v` and `k`. -/
noncomputable def Tf (u v k ρ : ℝ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  wi ((v - k) / 2) (G0 (pA u v) (pB u v) ((v - k) / 2 : ℝ) (ρ / 4) f w)

variable {u v k ρ : ℝ} {E : ℂ} {f : ℂ → ℂ}

/-- The integrand of the equation is a derivative in `θ`. -/
theorem integrand (hf : Sol (qL ((u + v) / 2) ((u - v) / 2) (2 * k) ρ E) f) {w : ℂ} (hw : w ∈ RH) {s : ℝ} (hs : s = (v - k) / 2) (θ : ℝ) :
    G2 (pA u v) (pB u v) s (ρ / 4) f w θ - qL ((u + k) / 2) ((u - k) / 2) (2 * v) ρ E w * G0 (pA u v) (pB u v) s (ρ / 4) f w θ =
      4 * (s / 2 * cos ((θ / 2 : ℝ) : ℂ) * Ph (pA u v) (pB u v) s (ρ / 4) f w θ + sin ((θ / 2 : ℝ) : ℂ) * Ph' (pA u v) (pB u v) s (ρ / 4) f w θ) := by
  have hp := line_mem hw θ
  obtain ⟨p1, p2, p3⟩ := ne_of hp
  obtain ⟨w1, w2, w3⟩ := ne_of hw
  have h5 := (ne_of (md_mem hw θ)).2.2
  rw [← exp_md] at h5
  have hx := exp_ne_zero w
  have hy := exp_ne_zero (w + θ * I)
  have K := kernel_id (a := pA u v) (b := pB u v) (s := (s : ℂ)) (t := (ρ : ℂ) / 4) (u := u) (v := v) (k := k) rfl rfl (by rw [hs]; push_cast; ring) hx hy w1 w2 p1 p2 h5
  have L := la_eq (a := pA u v) (b := pB u v) (s := (s : ℂ)) (t := (ρ : ℂ) / 4) hx hy w1 w2 p1 p2 h5
  have hr : exp (w + θ * I) = exp w * exp (((θ / 2 : ℝ) : ℂ) * I) ^ 2 := by
    rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  have hr0 := exp_ne_zero (((θ / 2 : ℝ) : ℂ) * I)
  have hc : 2 * cos ((θ / 2 : ℝ) : ℂ) * exp (((θ / 2 : ℝ) : ℂ) * I) = exp (((θ / 2 : ℝ) : ℂ) * I) ^ 2 + 1 := by
    rw [cos, neg_mul, exp_neg]; field_simp
  have hsn : 2 * I * sin ((θ / 2 : ℝ) : ℂ) * exp (((θ / 2 : ℝ) : ℂ) * I) = exp (((θ / 2 : ℝ) : ℂ) * I) ^ 2 - 1 := by
    rw [sin, neg_mul, exp_neg]
    generalize exp (((θ / 2 : ℝ) : ℂ) * I) = r at hr0 ⊢
    field_simp
    linear_combination (1 - r ^ 2) * I_sq
  unfold G2 G0 Ph Ph'
  rw [hf.2 _ hp, qL_eq u v k ρ E hp, qL_eq u k v ρ E hw]
  unfold pa at *
  rw [L] at K ⊢
  set X := exp w
  set Y := exp (w + θ * I)
  set r := exp (((θ / 2 : ℝ) : ℂ) * I)
  set e := exp (Lam (pA u v) (pB u v) s (ρ / 4) w θ)
  set n0 := nu (pA u v) (pB u v) s (ρ / 4) X Y
  set n1 := nu' (pA u v) (pB u v) s (ρ / 4) X Y
  set l := l2 (pA u v) (pB u v) s (ρ / 4) X Y
  set F := f (w + θ * I)
  set F' := deriv f (w + θ * I)
  linear_combination e * F * K - s * X * n0 * e * F * hc - 2 * X * e * ((n0 / 2 + n1 + n0 * l) * F + n0 * F') * hsn +
    (s * n0 * e * F + 2 * e * ((n0 / 2 + n1 + n0 * l) * F + n0 * F')) * hr

/-- The integral of the equation vanishes. -/
theorem wi_zero (hf : Sol (qL ((u + v) / 2) ((u - v) / 2) (2 * k) ρ E) f) {w : ℂ} (hw : w ∈ RH) {s : ℝ} (hs : s = (v - k) / 2) (hs0 : 0 < s) :
    wi s (G2 (pA u v) (pB u v) s (ρ / 4) f w) = qL ((u + k) / 2) ((u - k) / 2) (2 * v) ρ E w * wi s (G0 (pA u v) (pB u v) s (ρ / 4) f w) := by
  obtain ⟨j0, j1, j2⟩ := G_jc (a := pA u v) (b := pB u v) (s := (s : ℂ)) (t := (ρ : ℂ) / 4) hf.1
  have i2 := wi_int hs0 (j2.at hw)
  have i0 := wi_int hs0 (j0.at hw)
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have cP : Continuous (Ph (pA u v) (pB u v) s (ρ / 4) f w) := continuous_iff_continuousAt.2 fun θ => (Ph_th hf.1 hw θ).continuousAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hπ
    (f := fun θ => 4 * (((Real.sin (θ / 2) ^ s : ℝ) : ℂ) * Ph (pA u v) (pB u v) s (ρ / 4) f w θ))
    (f' := fun θ => (wt s θ : ℂ) * G2 (pA u v) (pB u v) s (ρ / 4) f w θ -
      qL ((u + k) / 2) ((u - k) / 2) (2 * v) ρ E w * ((wt s θ : ℂ) * G0 (pA u v) (pB u v) s (ρ / 4) f w θ))
    (Continuous.continuousOn (by
      refine continuous_const.mul (Continuous.mul (continuous_ofReal.comp ?_) cP)
      exact (by fun_prop : Continuous fun θ : ℝ => Real.sin (θ / 2)).rpow_const fun _ => Or.inr hs0.le))
    (fun θ hθ => by
      have h1 := sin_pos' hθ
      have h2 : HasDerivAt (fun θ : ℝ => Real.sin (θ / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := ((hasDerivAt_id θ).div_const 2).sin
      have h3 := ((h2.rpow_const (p := s) (Or.inl h1.ne')).ofReal_comp.fun_mul (Ph_th (a := pA u v) (b := pB u v) (s := (s : ℂ)) (t := (ρ : ℂ) / 4) hf.1 hw θ)).const_mul 4
      refine h3.congr_deriv ?_
      have h4 := integrand hf hw hs θ
      have h5 : Real.sin (θ / 2) ^ s = wt s θ * Real.sin (θ / 2) := by
        unfold wt; rw [← Real.rpow_add_one h1.ne']; congr 1; ring
      rw [h5, show Real.sin (θ / 2) ^ (s - 1) = wt s θ from rfl]
      rw [← ofReal_cos, ← ofReal_sin] at h4
      push_cast at h4 ⊢
      linear_combination (-(wt s θ : ℂ)) * h4)
    (i2.sub (i0.const_mul _))
  rw [intervalIntegral.integral_sub i2 (i0.const_mul _), intervalIntegral.integral_const_mul] at h
  have e1 : Real.sin (2 * Real.pi / 2) = 0 := by rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_pi]
  rw [e1, zero_div, Real.sin_zero, Real.zero_rpow hs0.ne'] at h
  simp only [ofReal_zero, zero_mul, mul_zero, sub_zero] at h
  exact sub_eq_zero.1 h

/-- The transform of a solution. -/
theorem Tf_sol (hvk : k < v) (hf : Sol (qL ((u + v) / 2) ((u - v) / 2) (2 * k) ρ E) f) :
    Sol (qL ((u + k) / 2) ((u - k) / 2) (2 * v) ρ E) (Tf u v k ρ f) := by
  have hs0 : 0 < (v - k) / 2 := by linarith
  obtain ⟨j0, j1, j2⟩ := G_jc (a := pA u v) (b := pB u v) (s := (((v - k) / 2 : ℝ) : ℂ)) (t := (ρ : ℂ) / 4) hf.1
  have d1 := fun w (hw : w ∈ RH) => wi_deriv hs0 j0 j1 (fun w hw θ => G0_w hf.1 hw θ) hw
  have d2 := fun w (hw : w ∈ RH) => wi_deriv hs0 j1 j2 (fun w hw θ => G1_w hf.1 hw θ) hw
  refine ⟨fun w hw => (d1 w hw).differentiableAt.differentiableWithinAt, fun w hw => ?_⟩
  have h1 : EqOn (deriv (Tf u v k ρ f)) (fun w => wi ((v - k) / 2) (G1 (pA u v) (pB u v) ((v - k) / 2 : ℝ) (ρ / 4) f w)) RH := fun z hz => (d1 z hz).deriv
  rw [deriv_eqOn h1 hw, (d2 w hw).deriv]
  exact wi_zero hf hw rfl hs0

/-- If the transform is not zero, the traces agree. -/
theorem trace_of_ne (hvk : k < v) (hf : Sol (qL ((u + v) / 2) ((u - v) / 2) (2 * k) ρ E) f) {w : ℂ} (hw : w ∈ RH) (hne : Tf u v k ρ f w ≠ 0) :
    TR ((u + v) / 2) ((u - v) / 2) (2 * k) one_pos ρ E = TR ((u + k) / 2) ((u - k) / 2) (2 * v) one_pos ρ E := by
  have hs0 : 0 < (v - k) / 2 := by linarith
  refine trace_eq_of_map (Tf u v k ρ) (fun f hf => Tf_sol hvk hf) (fun f w _ => ?_) (fun f₁ f₂ f₃ h1 h2 h3 c h w hw => ?_) hf hw hne
  · unfold Tf G0
    congr 1; funext θ
    rw [Lam_per, show w + per + θ * I = w + θ * I + per by ring]
  · have i := fun (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g RH) => wi_int hs0 ((G_jc (a := pA u v) (b := pB u v) (s := (((v - k) / 2 : ℝ) : ℂ)) (t := (ρ : ℂ) / 4) hg).1.at hw)
    unfold Tf wi
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (i _ h1.1) ((i _ h2.1).const_mul c),
      ← intervalIntegral.integral_add ((i _ h1.1).sub ((i _ h2.1).const_mul c)) (i _ h3.1)]
    refine (intervalIntegral.integral_congr fun θ _ => ?_).trans intervalIntegral.integral_zero
    unfold G0
    linear_combination (wt ((v - k) / 2) θ : ℂ) * exp (Lam (pA u v) (pB u v) ((v - k) / 2 : ℝ) (ρ / 4) w θ) * h _ (line_mem hw θ)

end HearingSpins.Perm
