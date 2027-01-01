/-
"Which Wave at Zero?" (`masses.tex`), Section 2: the normalised series are the hypergeometric solution on the left and the confluent solution on the right.
-/
import ZeroWaves.WaveUL
import PhaseRule.ConnectionGaussSing
import PhaseRule.ConnectionKummer

namespace ZeroWaves.Ident

open Finset Complex PhaseRule PhaseRule.Connection ZeroWaves.Coeff ZeroWaves.Series ZeroWaves.Ser ZeroWaves.UL

theorem den_ne_of_im {z : ℂ} (hz : z.im ≠ 0) (j : ℕ) : den z (j + 1) ≠ 0 := by
  refine mul_ne_zero (by exact_mod_cast j.succ_ne_zero) fun h => hz ?_
  have := congrArg im h
  simpa using this

/-- The function in front of the exponential, as a function of `q = e^{-ω}`. -/
noncomputable def psi : End → ℂ → ℂ → ℂ
  | .left m dn, z, q => (1 + q) ^ (-z - m - 1 / 2 : ℂ) * (1 - q) ^ (m + 1 / 2 : ℂ) * psum (gco m (dn / 2) z) (4 * q / (1 + q) ^ 2)
  | .right lam, z, q => exp (-(q / 4) / 2) * psum (kco (lam / 2) z) (q / 4)

theorem small {q : ℂ} (hq : ‖q‖ < 1 / 10) : 1 + q ∈ slitPlane ∧ 1 - q ∈ slitPlane ∧ ‖4 * q / (1 + q) ^ 2‖ < 1 / 2 := by
  have h1 := abs_le.1 (abs_re_le_norm q)
  have h2 : 9 / 10 ≤ ‖1 + q‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-q)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  refine ⟨Or.inl (by rw [add_re, one_re]; linarith), Or.inl (by rw [sub_re, one_re]; linarith), ?_⟩
  rw [norm_div, norm_mul, norm_pow]
  simp only [RCLike.norm_ofNat]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem psi_diff (E : End) (z : ℂ) : DifferentiableOn ℂ (psi E z) (Metric.ball 0 (1 / 10)) := by
  intro q hq
  have hq : ‖q‖ < 1 / 10 := by simpa using hq
  refine DifferentiableAt.differentiableWithinAt ?_
  cases E with
  | left m dn =>
    obtain ⟨h1, h2, h3⟩ := small hq
    have h4 : 1 + q ≠ 0 := slitPlane_ne_zero h1
    have h5 := ((gco_conv m (dn / 2) z).hasDerivAt (h3.trans (by norm_num))).differentiableAt
    have h6 : DifferentiableAt ℂ (fun q : ℂ => 4 * q / (1 + q) ^ 2) q := by
      refine DifferentiableAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ h4)
    exact (((differentiableAt_id.const_add 1).cpow_const h1).mul ((differentiableAt_id.const_sub 1).cpow_const h2)).mul (DifferentiableAt.comp (g := psum (gco m (dn / 2) z)) (f := fun q : ℂ => 4 * q / (1 + q) ^ 2) q h5 h6)
  | right lam =>
    have h5 := ((kco_conv (lam / 2) z (‖q / 4‖ + 1)).hasDerivAt (lt_add_one _)).differentiableAt
    exact (by fun_prop : DifferentiableAt ℂ (fun q : ℂ => exp (-(q / 4) / 2)) q).mul (h5.comp (f := fun q : ℂ => q / 4) q (by fun_prop))

theorem coeff_zero_eq (A B C : ℂ) : gaussCoeff A B C 0 = 1 ∧ kummerCoeff A C 0 = 1 := by
  constructor <;> simp [gaussCoeff, kummerCoeff]

theorem psi_zero (E : End) (z : ℂ) : psi E z 0 = 1 := by
  cases E with
  | left m dn => simp [psi, psum_zero, gco, (coeff_zero_eq _ _ _).1]
  | right lam => simp [psi, psum_zero, kco, (coeff_zero_eq _ 0 _).2]

/-- The explicit solution. -/
noncomputable def sol : End → ℂ → ℂ → ℂ
  | .left m dn, z, w => gs m (dn / 2) z w
  | .right lam, z, w => ks (lam / 2) z (-w)

theorem sol_eq (E : End) (z w : ℂ) : exp (-(z / 2) * w) * psi E z (exp (-w)) = sol E z w := by
  cases E with
  | left m dn => simp only [psi, sol, gs, pf, uu]; ring
  | right lam => simp only [psi, sol, ks, pk, vv]; rw [← mul_assoc]; congr 3; ring

theorem in_RH {w : ℂ} (hw : ‖exp (-w)‖ < 1) : w ∈ RH := by
  rw [norm_exp, neg_re, Real.exp_lt_one_iff] at hw
  show 0 < w.re
  linarith

/-- **The identification.** -/
theorem ident (E : End) {z : ℂ} (hz : z.im ≠ 0) : Conv (cc (pa E) z) (1 / 10) ∧ (∀ w, ‖exp (-w)‖ < 1 / 10 → fn z (cc (pa E) z) w = sol E z w) ∧
    ∀ s M, 0 < s → s < 1 / 10 → (∀ ξ, ‖ξ‖ = s → ‖psi E z ξ‖ ≤ M) → ∀ j, ‖cc (pa E) z j‖ ≤ M / s ^ j := by
  have hg : Gd E 2 := by cases E <;> norm_num [Gd]
  have hc : Conv (pa E) (1 / 10) := conv_mono (pa_conv hg) (by norm_num)
  have key : ∃ g : ℂ → ℂ, (∀ w, ‖exp (-w)‖ < 1 / 10 → HasDerivAt (fun w => exp (-(z / 2) * w) * psi E z (exp (-w))) (g w) w) ∧
      ∀ w, ‖exp (-w)‖ < 1 / 10 → HasDerivAt g ((z ^ 2 / 4 + psum (pa E) (exp (-w))) * (exp (-(z / 2) * w) * psi E z (exp (-w)))) w := by
    simp only [sol_eq]
    cases E with
    | left m dn =>
      refine ⟨fun w => pf m z w * gs' m (dn / 2) z w, fun w hw => ?_, fun w hw => ?_⟩
      all_goals have h1 := in_RH (hw.trans (by norm_num))
      all_goals have h2 : ‖uu w‖ < 1 := (small hw).2.2.trans (by norm_num)
      · exact hasDerivAt_gs m _ z h1 h2
      · rw [psum_left m dn h1]
        refine (gs_ode m (dn / 2) 0 hz h1 h2).congr_deriv ?_
        simp only [qL, sol]; ring
    | right lam =>
      have hn : ∀ w : ℂ, HasDerivAt (fun w : ℂ => -w) (-1) w := fun w => hasDerivAt_neg w
      refine ⟨fun w => -(pk z (-w) * ks' (lam / 2) z (-w)), fun w hw => ?_, fun w hw => ?_⟩
      · exact ((hasDerivAt_ks (lam / 2) z (-w)).comp w (hn w)).congr_deriv (by ring)
      · rw [psum_right]
        refine ((ks_ode 0 0 lam hz (-w)).comp w (hn w)).neg.congr_deriv ?_
        simp only [qR, sol, rr]; push_cast; ring
  obtain ⟨g, g1, g2⟩ := key
  obtain ⟨c1, c2, c3⟩ := UL.ident (by norm_num) hc (pa_zero E) (psi_diff E z) (psi_zero E z) (den_ne_of_im hz) g1 g2
  exact ⟨c1, fun w hw => by rw [fn, c2 _ hw, sol_eq], c3⟩

end ZeroWaves.Ident
