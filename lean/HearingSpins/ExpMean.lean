/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the means over a period of the first-order corrections on both sides.
-/
import HearingSpins.ExpForm
import PhaseRule.Connection

namespace HearingSpins.ExpMean

open Complex Filter Topology Set PhaseRule PhaseRule.Connection ExpForm

theorem mean_comb {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) (hg : DifferentiableOn ℂ g RH) (z a b : ℂ) {s : ℝ} (hs : 0 < s) :
    mean z (fun w => a * f w + b * g w) s = a * mean z f s + b * mean z g s := by
  have hc : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f RH → IntervalIntegrable (fun t => exp (-(z / 2) * pt s t) * f (pt s t)) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun {f} hf => ((weight_diff hf z).continuousOn.comp_continuous (by unfold pt; fun_prop) fun t => pt_mem hs t).intervalIntegrable _ _
  unfold mean
  have e : (fun t : ℝ => exp (-(z / 2) * pt s t) * (a * f (pt s t) + b * g (pt s t))) =
      fun t : ℝ => a * (exp (-(z / 2) * pt s t) * f (pt s t)) + b * (exp (-(z / 2) * pt s t) * g (pt s t)) := by funext t; ring
  rw [e, intervalIntegral.integral_add ((hc hf).const_mul a) ((hc hg).const_mul b), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Partial integration over the period. -/
theorem mean_deriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) {z : ℂ} (h : HasMultiplier (mu z) f) {s : ℝ} (hs : 0 < s) :
    mean z (deriv f) s = z / 2 * mean z f s := by
  have hpt : ∀ t : ℝ, HasDerivAt (fun t : ℝ => pt s t) I t := fun t => by
    unfold pt; simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (s : ℂ)
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (-(z / 2) * pt s t) * f (pt s t))
      (I * (exp (-(z / 2) * pt s t) * (1 * deriv f (pt s t) + (-(z / 2)) * f (pt s t)))) t := fun t => by
    have a1 : HasDerivAt (fun w : ℂ => exp (-(z / 2) * w) * f w) (exp (-(z / 2) * pt s t) * (1 * deriv f (pt s t) + (-(z / 2)) * f (pt s t))) (pt s t) := by
      have a2 : HasDerivAt (fun w : ℂ => exp (-(z / 2) * w)) (exp (-(z / 2) * pt s t) * -(z / 2)) (pt s t) := by
        simpa using ((hasDerivAt_id (pt s t)).const_mul (-(z / 2))).cexp
      exact (a2.fun_mul (hd1 hf (pt_mem hs t))).congr_deriv (by ring)
    exact a1.scomp t (hpt t)
  have hd' := hf.deriv isOpen_RH
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi) (fun t _ => hd t) (by
    refine Continuous.intervalIntegrable (continuous_const.mul ?_) _ _
    exact (weight_diff (f := fun w => 1 * deriv f w + (-(z / 2)) * f w) (diff_comb hd' hf 1 (-(z / 2))) z).continuousOn.comp_continuous
      (by unfold pt; fun_prop) fun t => pt_mem hs t)
  have hper : exp (-(z / 2) * pt s (2 * Real.pi)) * f (pt s (2 * Real.pi)) = exp (-(z / 2) * pt s 0) * f (pt s 0) := by
    have e : pt s (2 * Real.pi) = pt s 0 + per := by unfold pt per; push_cast; ring
    have h1 : f (pt s 0 + per) = mu z * f (pt s 0) := h _ (pt_mem hs 0)
    rw [e, h1, ← mul_assoc, mu, ← exp_add]
    congr 2; unfold per; ring
  rw [hper, sub_self, intervalIntegral.integral_const_mul] at hi
  have h2 := mean_comb hd' hf z 1 (-(z / 2)) hs
  unfold mean at h2 ⊢
  rw [(mul_eq_zero.1 hi).resolve_left I_ne_zero, mul_zero] at h2
  linear_combination -h2

/-- The multiplier is not changed by the factor `e^{jw}`. -/
theorem mult_exp {μ : ℂ} {f : ℂ → ℂ} (h : HasMultiplier μ f) (j : ℤ) : HasMultiplier μ fun w => exp (j * w) * f w := fun w hw => by
  have h1 := h w hw
  simp only at h1 ⊢
  rw [h1, mul_add, exp_add, exp_int_mul_two_pi_mul_I]; ring

theorem diff_exp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) (j : ℤ) : DifferentiableOn ℂ (fun w => exp (j * w) * f w) RH :=
  (by fun_prop : Differentiable ℂ fun w : ℂ => exp (j * w)).differentiableOn.fun_mul hf

theorem mult_deriv' {μ : ℂ} {f : ℂ → ℂ} (h : HasMultiplier μ f) : HasMultiplier μ (deriv f) := fun _ hw => mult_deriv h hw

/-- The means of `e^{jw} F'`. -/
theorem mean_exp_deriv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) {z : ℂ} (h : HasMultiplier (mu z) f) (j : ℤ) {s : ℝ} (hs : 0 < s) :
    mean z (fun w => exp (j * w) * deriv f w) s = (z / 2 - j) * mean z (fun w => exp (j * w) * f w) s := by
  have h1 := mean_deriv (diff_exp hf j) (mult_exp h j) hs
  have hE : ∀ t : ℝ, deriv (fun w => exp (j * w) * f w) (pt s t) = 1 * (exp (j * pt s t) * deriv f (pt s t)) + j * (exp (j * pt s t) * f (pt s t)) := fun t => by
    have a : HasDerivAt (fun w : ℂ => exp (j * w)) (exp (j * pt s t) * j) (pt s t) := by simpa using ((hasDerivAt_id (pt s t)).const_mul (j : ℂ)).cexp
    rw [(a.fun_mul (hd1 hf (pt_mem hs t))).deriv]; ring
  have h2 : mean z (deriv fun w => exp (j * w) * f w) s = mean z (fun w => 1 * (exp (j * w) * deriv f w) + j * (exp (j * w) * f w)) s := by
    unfold mean; simp only [hE]
  rw [h2, mean_comb (diff_exp (hf.deriv isOpen_RH) j) (diff_exp hf j) z _ _ hs] at h1
  linear_combination h1

theorem mean_exp_deriv2 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) {z : ℂ} (h : HasMultiplier (mu z) f) (j : ℤ) {s : ℝ} (hs : 0 < s) :
    mean z (fun w => exp (j * w) * deriv (deriv f) w) s = (z / 2 - j) ^ 2 * mean z (fun w => exp (j * w) * f w) s := by
  rw [mean_exp_deriv (hf.deriv isOpen_RH) (mult_deriv' h) j hs, mean_exp_deriv hf h j hs]; ring

/-! ### Left -/

/-- The unperturbed solution on the left is `e^{-zw/2}` times a holomorphic function of `e^{-w}`. -/
theorem fl_form (m : ℕ) (n lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) : ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 (1 / 7)) ∧ H 0 = 1 ∧
    ∀ w ∈ H2, fl m n lam z w = exp (-(z / 2) * w) * H (exp (-w)) := by
  obtain ⟨h1, h2⟩ := fl_spec m n lam hz
  refine ⟨fun q => (1 + q) ^ (-z - m - 1 / 2 : ℂ) * (1 - q) ^ (m + 1 / 2 : ℂ) * psum (gco m n z) (4 * q / (1 + q) ^ 2), fun q hq => ?_, ?_, fun w hw => ?_⟩
  · have hq' : ‖q‖ < 1 / 7 := mem_ball_zero_iff.1 hq
    have s1 : 1 + q ∈ slitPlane := mem_slitPlane_of_norm_lt_one (by linarith)
    have s2 : 1 - q ∈ slitPlane := by rw [sub_eq_add_neg]; exact mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; linarith)
    have h3 : 6 / 7 < ‖1 + q‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-q)
      rw [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith
    have hu : ‖4 * q / (1 + q) ^ 2‖ < 1 := by
      rw [norm_div, norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by simp, div_lt_one (by positivity)]
      nlinarith
    have d1 : DifferentiableAt ℂ (fun q : ℂ => 4 * q / (1 + q) ^ 2) q := by
      have := pow_ne_zero 2 (slitPlane_ne_zero s1)
      fun_prop (disch := assumption)
    have d2 : DifferentiableAt ℂ (fun q => psum (gco m n z) (4 * q / (1 + q) ^ 2)) q :=
      DifferentiableAt.comp (g := psum (gco m n z)) (f := fun q : ℂ => 4 * q / (1 + q) ^ 2) q ((gco_conv m n z).hasDerivAt hu).differentiableAt d1
    have d3 : DifferentiableAt ℂ (fun q : ℂ => (1 + q) ^ (-z - m - 1 / 2 : ℂ)) q := (by fun_prop : DifferentiableAt ℂ (fun q : ℂ => 1 + q) q).cpow_const s1
    have d4 : DifferentiableAt ℂ (fun q : ℂ => (1 - q) ^ (m + 1 / 2 : ℂ)) q := (by fun_prop : DifferentiableAt ℂ (fun q : ℂ => 1 - q) q).cpow_const s2
    exact ((d3.mul d4).mul d2).differentiableWithinAt
  · simp [psum_zero, gco, gaussCoeff]
  · rw [h2 hw, gs, pf, uu]; ring

theorem exp3 : Real.exp (-3) < 1 / 7 := by
  rw [Real.exp_neg, one_div]
  refine inv_strictAnti₀ (by norm_num) ?_
  have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have := Real.exp_one_gt_d9
  have h4 : 4 < Real.exp 1 * Real.exp 1 := by nlinarith
  nlinarith

theorem pt3 (t : ℝ) : pt 3 t ∈ H2 := by show 2 < (pt 3 t).re; simp [pt]; norm_num

/-- The mean of `K(e^{-w}) F` is `K(0)`. -/
theorem mean_left (m : ℕ) (n lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) {K : ℂ → ℂ} (hK : DifferentiableOn ℂ K (Metric.ball 0 (1 / 7))) :
    mean (-z) (fun w => K (exp (-w)) * fl m n lam z w) 3 = K 0 := by
  obtain ⟨H, h1, h2, h3⟩ := fl_form m n lam hz
  have h4 := circ' (hK.fun_mul h1) (r := Real.exp (-3)) (by positivity) exp3
  simp only [h2, mul_one] at h4
  rw [← h4]
  unfold mean
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e1 : exp (-pt 3 t) = ((Real.exp (-3) : ℝ) : ℂ) * exp (-(t * I)) := by unfold pt; rw [neg_add, exp_add]; push_cast; rfl
  simp only
  rw [h3 _ (pt3 t), ← e1]
  have e2 : exp (-(-z / 2) * pt 3 t) * exp (-(z / 2) * pt 3 t) = 1 := by rw [← exp_add, show -(-z / 2) * pt 3 t + -(z / 2) * pt 3 t = 0 by ring, exp_zero]
  linear_combination (K (exp (-pt 3 t)) * H (exp (-pt 3 t))) * e2

theorem one_sub_ne {σ : ℂ} (hσ : σ.im ≠ 0) : 1 - σ ≠ 0 ∧ 1 + σ ≠ 0 :=
  ⟨fun h => hσ (by rw [← sub_eq_zero.1 h, one_im]), fun h => hσ (by rw [← neg_eq_of_add_eq_zero_right h, neg_im, one_im, neg_zero])⟩

/-- The first coefficient of the unperturbed solution on the left. -/
theorem mean_left_one (m : ℕ) (n lam : ℝ) {σ : ℂ} (hσ : σ.im ≠ 0) :
    (1 - σ) * mean σ (fun w => exp ((1 : ℤ) * w) * fl m n lam (-σ) w) 3 = m ^ 2 - n ^ 2 := by
  have hz : (-σ).im ≠ 0 := by simpa using hσ
  have hS := (fl_spec m n lam hz).1
  have hM := fl_mult m n lam hz
  rw [neg_neg] at hM
  have h1 := mean_exp_deriv2 hS.1 hM 1 (show (0 : ℝ) < 3 by norm_num)
  set K : ℂ → ℂ := fun Y => -(1 - 4 * (m : ℂ) ^ 2) / (4 * (1 - Y) ^ 2) - (4 * (n : ℂ) ^ 2 - 1) / (4 * (1 + Y) ^ 2) with hKd
  have hK : DifferentiableOn ℂ K (Metric.ball 0 (1 / 7)) := fun q hq => by
    have hq' : ‖q‖ < 1 / 7 := mem_ball_zero_iff.1 hq
    have s1 : 1 + q ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one (by linarith))
    have s2 : 1 - q ≠ 0 := by rw [sub_eq_add_neg]; exact slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; linarith))
    have h5 : 4 * (1 - q) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ s2)
    have h6 : 4 * (1 + q) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ s1)
    exact (by fun_prop (disch := assumption) : DifferentiableAt ℂ K q).differentiableWithinAt
  have h2 := mean_left m n lam hz hK
  rw [neg_neg] at h2
  have hF : ∀ t : ℝ, exp ((1 : ℤ) * pt 3 t) * deriv (deriv (fl m n lam (-σ))) (pt 3 t) =
      σ ^ 2 / 4 * (exp ((1 : ℤ) * pt 3 t) * fl m n lam (-σ) (pt 3 t)) + 1 * (K (exp (-pt 3 t)) * fl m n lam (-σ) (pt 3 t)) := fun t => by
    have hw : pt 3 t ∈ RH := H2_sub (pt3 t)
    rw [hS.2 _ hw, neg_sq]
    obtain ⟨c1, c2⟩ := cosh_ne hw
    generalize pt 3 t = w at *
    have hX := exp_ne_zero w
    have hc : cosh w = (exp w + (exp w)⁻¹) / 2 := by rw [cosh, exp_neg]
    have d1 : cosh w - 1 = (exp w - 1) ^ 2 / (2 * exp w) := by rw [hc]; field_simp; ring
    have d2 : cosh w + 1 = (exp w + 1) ^ 2 / (2 * exp w) := by rw [hc]; field_simp; ring
    rw [d1] at c1
    rw [d2] at c2
    have x1 : exp w - 1 ≠ 0 := fun h => c1 (by rw [h]; simp)
    have x2 : exp w + 1 ≠ 0 := fun h => c2 (by rw [h]; simp)
    have y1 : 1 - (exp w)⁻¹ = (exp w - 1) / exp w := by field_simp
    have y2 : 1 + (exp w)⁻¹ = (exp w + 1) / exp w := by field_simp
    simp only [qL, coeff, hKd]
    rw [exp_neg, d1, d2, y1, y2, Int.cast_one, one_mul]
    push_cast
    field_simp
    ring
  have h3 : mean σ (fun w => exp ((1 : ℤ) * w) * deriv (deriv (fl m n lam (-σ))) w) 3 =
      σ ^ 2 / 4 * mean σ (fun w => exp ((1 : ℤ) * w) * fl m n lam (-σ) w) 3 + 1 * mean σ (fun w => K (exp (-w)) * fl m n lam (-σ) w) 3 := by
    have hKF : DifferentiableOn ℂ (fun w => exp ((1 : ℤ) * w) * deriv (deriv (fl m n lam (-σ))) w) RH := diff_exp ((hS.1.deriv isOpen_RH).deriv isOpen_RH) 1
    have h4 := mean_comb hKF (diff_exp hS.1 1) σ 1 (-(σ ^ 2 / 4)) (show (0 : ℝ) < 3 by norm_num)
    have h5 : mean σ (fun w => 1 * (exp ((1 : ℤ) * w) * deriv (deriv (fl m n lam (-σ))) w) + -(σ ^ 2 / 4) * (exp ((1 : ℤ) * w) * fl m n lam (-σ) w)) 3 =
        mean σ (fun w => K (exp (-w)) * fl m n lam (-σ) w) 3 := by
      unfold mean
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only
      rw [hF t]; ring
    linear_combination h5 - h4
  rw [h3, h2] at h1
  have h6 : K 0 = m ^ 2 - n ^ 2 := by simp only [hKd]; norm_num; ring
  rw [h6] at h1
  rw [Int.cast_one] at h1 ⊢
  linear_combination -h1

/-- The mean of the correction on the left. -/
theorem mean_gL (m : ℕ) (n lam : ℝ) {σ : ℂ} (hσ : σ.im ≠ 0) (b : ℂ) {s : ℝ} (hs : 0 < s) :
    mean σ (gL b (fl m n lam (-σ))) s = b * (σ - 3) / 4 * ((m ^ 2 - n ^ 2) / (1 - σ)) := by
  have hz : (-σ).im ≠ 0 := by simpa using hσ
  have hS := (fl_spec m n lam hz).1
  have hM := fl_mult m n lam hz
  rw [neg_neg] at hM
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hGd : DifferentiableOn ℂ (gL b (fl m n lam (-σ))) RH := fun w hw =>
    (hasDerivAt_form hS (B₂ := fun w => b * sinh w) (fun w _ => (hasDerivAt_sinh w).const_mul b) (fun w _ => (hasDerivAt_cosh w).const_mul b) hw).differentiableAt.differentiableWithinAt
  have hsp : ∀ w, sinh (w + 2 * Real.pi * I) = sinh w ∧ cosh (w + 2 * Real.pi * I) = cosh w := fun w => by
    have a := exp_per w
    have a' := exp_neg_per w
    unfold per at a a'
    rw [sinh, cosh, sinh, cosh, a, a']; exact ⟨rfl, rfl⟩
  have hGm : HasMultiplier (mu σ) (gL b (fl m n lam (-σ))) := fun w hw => by
    have a1 := hM w hw
    have a2 : deriv (fl m n lam (-σ)) (w + 2 * Real.pi * I) = _ := mult_deriv hM hw
    simp only [gL, form]
    rw [a1, a2, (hsp w).1, (hsp w).2]; ring
  rw [mean_indep hGd hGm hs h3]
  have m1 := mean_left_one m n lam hσ
  have m0 : mean σ (fun w => exp ((-1 : ℤ) * w) * fl m n lam (-σ) w) 3 = 0 := by
    have := mean_left m n lam hz (K := fun Y => Y) differentiableOn_id
    rw [neg_neg] at this
    simpa using this
  have d1 := mean_exp_deriv hS.1 hM 1 h3
  have d0 := mean_exp_deriv hS.1 hM (-1) h3
  have hF' := hS.1.deriv isOpen_RH
  have c1 := mean_comb (diff_exp hF' 1) (diff_exp hF' (-1)) σ (b / 2) (-(b / 2)) h3
  have c2 := mean_comb (diff_exp hS.1 1) (diff_exp hS.1 (-1)) σ (-(b / 4)) (-(b / 4)) h3
  have c3 := mean_comb (diff_comb (diff_exp hF' 1) (diff_exp hF' (-1)) (b / 2) (-(b / 2))) (diff_comb (diff_exp hS.1 1) (diff_exp hS.1 (-1)) (-(b / 4)) (-(b / 4))) σ 1 1 h3
  have e : gL b (fl m n lam (-σ)) = fun w => 1 * (b / 2 * (exp ((1 : ℤ) * w) * deriv (fl m n lam (-σ)) w) + -(b / 2) * (exp ((-1 : ℤ) * w) * deriv (fl m n lam (-σ)) w)) +
      1 * (-(b / 4) * (exp ((1 : ℤ) * w) * fl m n lam (-σ) w) + -(b / 4) * (exp ((-1 : ℤ) * w) * fl m n lam (-σ) w)) := by
    funext w
    simp only [gL, form, sinh, cosh]
    push_cast
    rw [one_mul, neg_one_mul]; ring_nf
  rw [e, c3, c1, c2, d1, d0, m0]
  have hne := (one_sub_ne hσ).1
  set X := mean σ (fun w => exp ((1 : ℤ) * w) * fl m n lam (-σ) w) 3
  rw [← m1, mul_div_cancel_left₀ _ hne]
  push_cast
  ring

end HearingSpins.ExpMean
