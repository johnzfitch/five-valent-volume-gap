/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the mean of the first-order correction on the right, and the mean of the
product of the two unperturbed solutions.
-/
import HearingSpins.ExpMean

namespace HearingSpins.ExpMeanR

open Complex Filter Topology Set PhaseRule PhaseRule.Connection ExpForm ExpMean

/-- The entire function in the unperturbed solution on the right. -/
noncomputable def Hk (k : ℝ) (z v : ℂ) : ℂ := exp (-v / 2) * psum (kco k z) v

theorem Hk_diff (k : ℝ) (z : ℂ) : Differentiable ℂ (Hk k z) := fun v =>
  (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => exp (-v / 2)) v).mul ((kco_conv k z _).hasDerivAt (lt_big v)).differentiableAt

theorem Hk_zero (k : ℝ) (z : ℂ) : Hk k z 0 = 1 := by simp [Hk, psum_zero, kco, kummerCoeff]

theorem ks_form (k : ℝ) (z w : ℂ) : ks k z w = exp (z / 2 * w) * Hk k z (vv w) := by unfold ks pk Hk; ring

theorem vv_pt (s t : ℝ) : vv (pt s t) = ((Real.exp s / 4 : ℝ) : ℂ) * exp (t * I) := by unfold vv pt; rw [exp_add]; push_cast; ring

/-- The mean of an entire function of `e^w / 4` over a period. -/
theorem mean_entire {K : ℂ → ℂ} (hK : Differentiable ℂ K) (s : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, K (vv (pt s t)) = K 0 := by
  simp only [vv_pt]
  exact circ (R := Real.exp s / 4 + 1) hK.differentiableOn (by positivity) (lt_add_one _)

theorem mean_right_K (k : ℝ) (z : ℂ) {K : ℂ → ℂ} (hK : Differentiable ℂ K) (s : ℝ) : mean z (fun w => K (vv w) * ks k z w) s = K 0 := by
  have h := mean_entire (hK.fun_mul (Hk_diff k z)) s
  rw [Hk_zero, mul_one] at h
  rw [← h]
  unfold mean
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only
  have e2 : exp (-(z / 2) * pt s t) * exp (z / 2 * pt s t) = 1 := by rw [← exp_add, show -(z / 2) * pt s t + z / 2 * pt s t = 0 by ring, exp_zero]
  rw [ks_form]
  linear_combination (K (vv (pt s t)) * Hk k z (vv (pt s t))) * e2

/-- The mean of the product of the two solutions. -/
theorem mean_prod (k : ℝ) (z : ℂ) (s : ℝ) : ∫ t in (0 : ℝ)..2 * Real.pi, ks k z (pt s t) * ks k (-z) (pt s t) = 2 * Real.pi := by
  have h := mean_entire ((Hk_diff k z).fun_mul (Hk_diff k (-z))) s
  rw [Hk_zero, Hk_zero, mul_one, inv_mul_eq_iff_eq_mul₀ (by simp [Real.pi_ne_zero]), mul_one] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e2 : exp (z / 2 * pt s t) * exp (-z / 2 * pt s t) = 1 := by rw [← exp_add, show z / 2 * pt s t + -z / 2 * pt s t = 0 by ring, exp_zero]
  rw [ks_form, ks_form]
  linear_combination (Hk k z (vv (pt s t)) * Hk k (-z) (vv (pt s t))) * e2

/-- The first coefficient on the right. -/
theorem mean_right_one (m : ℕ) (n lam : ℝ) {σ : ℂ} (hσ : σ.im ≠ 0) {s : ℝ} (hs : 0 < s) :
    (1 + σ) * mean σ (fun w => exp ((-1 : ℤ) * w) * ks (lam / 2) σ w) s = lam / 16 := by
  obtain ⟨hS, hM, -, -⟩ := (right_model m n lam).1 σ hσ
  have h1 := mean_exp_deriv2 hS.1 hM (-1) hs
  have hK : Differentiable ℂ fun v : ℂ => v / 16 + (lam : ℂ) / 16 := by fun_prop
  have h2 := mean_right_K (lam / 2) σ hK s
  have hF : ∀ t : ℝ, exp ((-1 : ℤ) * pt s t) * deriv (deriv (ks (lam / 2) σ)) (pt s t) =
      σ ^ 2 / 4 * (exp ((-1 : ℤ) * pt s t) * ks (lam / 2) σ (pt s t)) + 1 * ((vv (pt s t) / 16 + (lam : ℂ) / 16) * ks (lam / 2) σ (pt s t)) := fun t => by
    rw [hS.2 _ (pt_mem hs t)]
    generalize pt s t = w
    have hX := exp_ne_zero w
    simp only [qR, rr_zero, vv]
    push_cast
    rw [neg_one_mul, exp_neg]
    field_simp
    ring
  have hKF : DifferentiableOn ℂ (fun w => exp ((-1 : ℤ) * w) * deriv (deriv (ks (lam / 2) σ)) w) RH := diff_exp ((hS.1.deriv isOpen_RH).deriv isOpen_RH) (-1)
  have h4 := mean_comb hKF (diff_exp hS.1 (-1)) σ 1 (-(σ ^ 2 / 4)) hs
  have h5 : mean σ (fun w => 1 * (exp ((-1 : ℤ) * w) * deriv (deriv (ks (lam / 2) σ)) w) + -(σ ^ 2 / 4) * (exp ((-1 : ℤ) * w) * ks (lam / 2) σ w)) s =
      mean σ (fun w => (vv w / 16 + (lam : ℂ) / 16) * ks (lam / 2) σ w) s := by
    unfold mean
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only
    rw [hF t]; ring
  rw [h5, h2, h1] at h4
  push_cast at h4 ⊢
  linear_combination -h4

theorem gR_diff (b : ℂ) {Q F : ℂ → ℂ} (hS : Sol Q F) : DifferentiableOn ℂ (gR b F) RH := fun w hw =>
  (hasDerivAt_form hS (B₂ := fun w => b * exp (-w)) (fun w _ => hasDerivAt_expneg b w) (fun w _ => by simpa using (hasDerivAt_expneg b w).fun_neg)
    hw).differentiableAt.differentiableWithinAt

theorem gR_mult {b μ : ℂ} {F : ℂ → ℂ} (hM : HasMultiplier μ F) : HasMultiplier μ (gR b F) := fun w hw => by
  have a1 := hM w hw
  have a2 : deriv F (w + 2 * Real.pi * I) = _ := mult_deriv hM hw
  have a' := exp_neg_per w
  unfold per at a'
  simp only [gR, form]
  rw [a1, a2, a']; ring

theorem gL_diff (b : ℂ) {Q F : ℂ → ℂ} (hS : Sol Q F) : DifferentiableOn ℂ (gL b F) RH := fun w hw =>
  (hasDerivAt_form hS (B₂ := fun w => b * sinh w) (fun w _ => (hasDerivAt_sinh w).const_mul b) (fun w _ => (hasDerivAt_cosh w).const_mul b)
    hw).differentiableAt.differentiableWithinAt

theorem gL_mult {b μ : ℂ} {F : ℂ → ℂ} (hM : HasMultiplier μ F) : HasMultiplier μ (gL b F) := fun w hw => by
  have a1 := hM w hw
  have a2 : deriv F (w + 2 * Real.pi * I) = _ := mult_deriv hM hw
  have a := exp_per w
  have a' := exp_neg_per w
  unfold per at a a'
  have h1 : sinh (w + 2 * Real.pi * I) = sinh w := by rw [sinh, sinh, a, a']
  have h2 : cosh (w + 2 * Real.pi * I) = cosh w := by rw [cosh, cosh, a, a']
  simp only [gL, form]
  rw [a1, a2, h1, h2]; ring

/-- The mean of the correction on the right. -/
theorem mean_gR (m : ℕ) (n lam : ℝ) {σ : ℂ} (hσ : σ.im ≠ 0) (b : ℂ) {s : ℝ} (hs : 0 < s) :
    mean σ (gR b (ks (lam / 2) σ)) s = b * (σ + 3) / 2 * (lam / 16 / (1 + σ)) := by
  obtain ⟨hS, hM, -, -⟩ := (right_model m n lam).1 σ hσ
  have m1 := mean_right_one m n lam hσ hs
  have d1 := mean_exp_deriv hS.1 hM (-1) hs
  have c1 := mean_comb (diff_exp (hS.1.deriv isOpen_RH) (-1)) (diff_exp hS.1 (-1)) σ b (b / 2) hs
  have e : gR b (ks (lam / 2) σ) = fun w => b * (exp ((-1 : ℤ) * w) * deriv (ks (lam / 2) σ) w) + b / 2 * (exp ((-1 : ℤ) * w) * ks (lam / 2) σ w) := by
    funext w
    simp only [gR, form]
    push_cast
    rw [neg_one_mul]; ring
  rw [e, c1, d1, ← m1, mul_div_cancel_left₀ _ (one_sub_ne hσ).2]
  push_cast
  ring

/-- The sum of the four first-order terms. -/
theorem sum_terms (m : ℕ) (n lam : ℝ) {κ : ℂ} (hκ : κ.im ≠ 0) :
    ((br m n κ / 8 - br m n κ * (κ + 3) / 2 * (lam / 16 / (1 + κ))) - (br m n κ / 8 - br m n κ * (-κ + 3) / 2 * (lam / 16 / (1 + -κ)))) -
      ((-(bl lam κ * m) - bl lam κ * (κ - 3) / 4 * ((m ^ 2 - n ^ 2) / (1 - κ))) - (-(bl lam κ * m) - bl lam κ * (-κ - 3) / 4 * ((m ^ 2 - n ^ 2) / (1 - -κ)))) =
      lam / 2 * (m ^ 2 - n ^ 2) * (κ / (κ ^ 2 - 1) ^ 2) := by
  obtain ⟨h1, h2⟩ := one_sub_ne hκ
  have h3 : 1 + -κ ≠ 0 := by rwa [← sub_eq_add_neg]
  have h4 : 1 - -κ ≠ 0 := by rwa [sub_neg_eq_add]
  have e : κ ^ 2 - 1 = -((1 - κ) * (1 + κ)) := by ring
  unfold br bl
  simp only [ofReal_natCast]
  rw [e, ← sub_eq_add_neg 1 κ, sub_neg_eq_add]
  field_simp
  ring

end HearingSpins.ExpMeanR
