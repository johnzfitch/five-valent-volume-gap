/-
Tools for `connection`: the unperturbed solution on the left as a solution in the whole right half-plane, its multiplier, its mean and its size.
-/
import PhaseRule.ConnectionModel

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- The half-plane in which the series is used directly. -/
def H2 : Set ℂ := {w | 2 < w.re}

theorem isOpen_H2 : IsOpen H2 := isOpen_lt continuous_const continuous_re

theorem H2_sub : H2 ⊆ RH := fun w hw => by
  have h : (2 : ℝ) < w.re := hw
  show 0 < w.re
  linarith

theorem uu_eq_of_norm {w : ℂ} (hw : w ∈ RH) : ‖uu w‖ ≤ 4 * Real.exp (-w.re) / (1 - Real.exp (-w.re)) ^ 2 := by
  have h1 : ‖exp (-w)‖ = Real.exp (-w.re) := by rw [norm_exp, neg_re]
  have h2 := norm_expneg_lt hw
  have h3 : 1 - Real.exp (-w.re) ≤ ‖1 + exp (-w)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-exp (-w))
    rwa [norm_one, norm_neg, h1, sub_neg_eq_add] at this
  rw [h1] at h2
  have h4 : 0 < 1 - Real.exp (-w.re) := by linarith
  unfold uu
  rw [norm_div, norm_mul, norm_pow, h1, show ‖(4 : ℂ)‖ = 4 by simp]
  gcongr

theorem uu_lt {w : ℂ} (hw : w ∈ H2) : ‖uu w‖ < 1 := by
  refine (uu_eq_of_norm (H2_sub hw)).trans_lt ?_
  have h1 : Real.exp (-w.re) < 1 / 7 := by
    have hw' : 2 < w.re := hw
    rw [Real.exp_neg, one_div]
    refine inv_strictAnti₀ (by norm_num) ?_
    have h2 : Real.exp 2 < Real.exp w.re := Real.exp_lt_exp.2 hw'
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9]
  have h0 := Real.exp_pos (-w.re)
  rw [div_lt_one (by nlinarith)]
  nlinarith

theorem exists_ext (m : ℕ) (n lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) : ∃ F, Sol (qL m n lam 0 (z ^ 2 / 4)) F ∧ EqOn F (gs m n z) H2 := by
  have h3 : (3 : ℂ) ∈ H2 := by show (2 : ℝ) < (3 : ℂ).re; norm_num
  have hq := qL_diff m n lam 0 (z ^ 2 / 4)
  have hd : ∀ w ∈ H2, HasDerivAt (gs m n z) (pf m z w * gs' m n z w) w := fun w hw => hasDerivAt_gs m n z (H2_sub hw) (uu_lt hw)
  have hdd : ∀ w ∈ H2, deriv (deriv (gs m n z)) w = qL m n lam 0 (z ^ 2 / 4) w * gs m n z w := fun w hw => by
    have h1 : deriv (gs m n z) =ᶠ[𝓝 w] fun w => pf m z w * gs' m n z w :=
      eventuallyEq_of_mem (isOpen_H2.mem_nhds hw) fun x hx => (hd x hx).deriv
    rw [h1.deriv_eq, (gs_ode m n lam hz (H2_sub hw) (uu_lt hw)).deriv]
  obtain ⟨F, hF, f1, f2⟩ := exists_sol hq (H2_sub h3) (gs m n z 3) (deriv (gs m n z) 3)
  exact ⟨F, hF, ode_unique isOpen_H2 (convex_halfSpace_re_gt 2).isPreconnected (hq.mono H2_sub) (hF.1.mono H2_sub)
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => hF.2 w (H2_sub hw)) hdd h3 f1 f2⟩

open Classical in
/-- The unperturbed solution on the left. -/
noncomputable def fl (m : ℕ) (n lam : ℝ) (z : ℂ) : ℂ → ℂ := if hz : z.im ≠ 0 then (exists_ext m n lam hz).choose else 0

theorem fl_spec (m : ℕ) (n lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) : Sol (qL m n lam 0 (z ^ 2 / 4)) (fl m n lam z) ∧ EqOn (fl m n lam z) (gs m n z) H2 := by
  unfold fl
  rw [dif_pos hz]
  exact (exists_ext m n lam hz).choose_spec

theorem uu_per (w : ℂ) : uu (w + per) = uu w := by unfold uu; rw [exp_neg_per]

theorem gs_per (m : ℕ) (n : ℝ) (z w : ℂ) : gs m n z (w + per) = mu (-z) * gs m n z w := by
  unfold gs pf
  rw [uu_per, exp_neg_per, mul_add, exp_add, mu, show -(z / 2) * per = Real.pi * I * -z by unfold per; ring]
  ring

theorem fl_mult (m : ℕ) (n lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) : HasMultiplier (mu (-z)) (fl m n lam z) := by
  obtain ⟨h1, h2⟩ := fl_spec m n lam hz
  have h3 : (3 : ℂ) ∈ H2 := by show (2 : ℝ) < (3 : ℂ).re; norm_num
  have ht : Sol (qL m n lam 0 (z ^ 2 / 4)) fun w => fl m n lam z (w + per) := by
    have := h1.translate per_re.ge
    simpa only [qL_per] using this
  have hE : ∀ w ∈ H2, fl m n lam z (w + per) = mu (-z) * fl m n lam z w := fun w hw => by
    have hw' : w + per ∈ H2 := by show 2 < (w + per).re; rw [add_re, per_re, add_zero]; exact hw
    rw [h2 hw', h2 hw, gs_per]
  have hE' : (fun w => fl m n lam z (w + per)) =ᶠ[𝓝 3] fun w => mu (-z) * fl m n lam z w := eventuallyEq_of_mem (isOpen_H2.mem_nhds h3) hE
  have := Sol.unique (qL_diff m n lam 0 (z ^ 2 / 4)) ht (h1.smul (mu (-z))) (H2_sub h3) (hE 3 h3) hE'.deriv_eq
  exact fun w hw => this hw

theorem fl_mean (m : ℕ) (n lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) {s : ℝ} (hs : 0 < s) : mean (-z) (fl m n lam z) s = 1 := by
  obtain ⟨h1, h2⟩ := fl_spec m n lam hz
  rw [mean_indep h1.1 (fl_mult m n lam hz) hs (show (0 : ℝ) < 3 by norm_num)]
  set H : ℂ → ℂ := fun q => (1 + q) ^ (-z - m - 1 / 2 : ℂ) * (1 - q) ^ (m + 1 / 2 : ℂ) * psum (gco m n z) (4 * q / (1 + q) ^ 2) with hH
  have he : Real.exp (-2) < 1 / 7 := by
    rw [Real.exp_neg, one_div]
    refine inv_strictAnti₀ (by norm_num) ?_
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9]
  have hHd : DifferentiableOn ℂ H (Metric.ball 0 (1 / 7)) := fun q hq => by
    have hq' : ‖q‖ < 1 / 7 := mem_ball_zero_iff.1 hq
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
  have h4 := circ' hHd (r := Real.exp (-3)) (by positivity) ((Real.exp_lt_exp.2 (by norm_num)).trans he)
  have h5 : H 0 = 1 := by simp [hH, psum_zero, gco, gaussCoeff]
  rw [h5] at h4
  rw [← h4]
  unfold mean
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hm : pt 3 t ∈ H2 := by show 2 < (pt 3 t).re; simp [pt]; norm_num
  have e1 : exp (-pt 3 t) = ((Real.exp (-3) : ℝ) : ℂ) * exp (-(t * I)) := by unfold pt; rw [neg_add, exp_add]; push_cast; rfl
  rw [h2 hm, gs, pf, uu, e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← exp_add, show -(-z / 2) * pt 3 t + -(z / 2) * pt 3 t = 0 by ring, exp_zero, one_mul]

theorem fl_dat (m : ℕ) (n lam Z : ℝ) : ∃ (s D : ℝ) (N : ℕ), 0 < s ∧ 0 ≤ D ∧ ∀ z : ℂ, ‖z‖ ≤ Z → z.im ≠ 0 → |z.im| ≤ 1 → dat (fl m n lam z) s ≤ D * |z.im|⁻¹ ^ N := by
  set Z' := max Z 0
  have hZ' : 0 ≤ Z' := le_max_right _ _
  obtain ⟨K, J, hK, hb⟩ := gco_bound m n hZ'
  have hK0 : 0 < K := by linarith
  set s := max 3 (Real.log (8 * K)) with hs
  have hs3 : 3 ≤ s := le_max_left _ _
  have hsm : (s : ℂ) ∈ H2 := by show 2 < (s : ℂ).re; rw [ofReal_re]; linarith
  have hsR := H2_sub hsm
  set t := ‖uu s‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hKt : K * t < 1 := by
    have h1 : Real.exp (-s) ≤ 1 / (8 * K) := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by positivity) ?_
      calc 8 * K = Real.exp (Real.log (8 * K)) := (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.2 (le_max_right _ _)
    have h2 : t ≤ 4 * Real.exp (-s) := by
      have h3 : (1 : ℝ) ≤ ‖(1 : ℂ) + exp (-(s : ℂ))‖ := by
        rw [show (1 : ℂ) + exp (-(s : ℂ)) = ((1 + Real.exp (-s) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_of_nonneg (by positivity)]
        linarith [Real.exp_pos (-s)]
      rw [ht, uu, norm_div, norm_mul, norm_pow, show ‖(4 : ℂ)‖ = 4 by simp, norm_exp, neg_re, ofReal_re]
      exact div_le_self (by positivity) (one_le_pow₀ h3)
    calc K * t ≤ K * (4 * (1 / (8 * K))) := by gcongr; linarith
      _ = 1 / 2 := by field_simp; norm_num
      _ < 1 := by norm_num
  have hn : ‖K * t‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
  have hs1 : Summable fun j : ℕ => K ^ j * t ^ j := (summable_geometric_of_norm_lt_one hn).congr fun j => mul_pow _ _ _
  have hs2 : Summable fun j : ℕ => ((j : ℝ) + 1) * K ^ (j + 1) * t ^ j := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
    refine ((h1.add (summable_geometric_of_norm_lt_one hn)).mul_left K).congr fun j => ?_
    rw [mul_pow, pow_one]; ring
  set S₁ := ∑' j : ℕ, K ^ j * t ^ j
  set S₂ := ∑' j : ℕ, ((j : ℝ) + 1) * K ^ (j + 1) * t ^ j
  have hS1 : 0 ≤ S₁ := tsum_nonneg fun j => by positivity
  have hS2 : 0 ≤ S₂ := tsum_nonneg fun j => by positivity
  obtain ⟨p1, p2⟩ := slit hsR
  have p1' := slitPlane_ne_zero p1
  have p2' := slitPlane_ne_zero p2
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) Z').exists_bound_of_continuousOn (f := fun z => pf m z s) (by
    refine Continuous.continuousOn ?_
    unfold pf
    exact ((by fun_prop : Continuous fun z : ℂ => exp (-(z / 2) * s)).mul (Continuous.const_cpow (by fun_prop) (Or.inl p1'))).mul continuous_const)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) Z').exists_bound_of_continuousOn (f := fun z => lf m z s) (by unfold lf; fun_prop)
  set M' := max M 0
  set M₁' := max M₁ 0
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hM10 : 0 ≤ M₁' := le_max_right _ _
  set V := ‖uu' s‖
  have hV : 0 ≤ V := norm_nonneg _
  refine ⟨s, M' * (S₁ + (M₁' * S₁ + V * S₂)), J, by linarith, by positivity, fun z hz him h1 => ?_⟩
  have hz' : ‖z‖ ≤ Z' := hz.trans (le_max_left _ _)
  obtain ⟨b1, b2⟩ := psum_bound (hb z hz' him h1) ht0 hs1 hs2 (u := uu s) rfl
  have hp : ‖pf m z s‖ ≤ M' := (hM z (by simpa using hz')).trans (le_max_left _ _)
  have hl : ‖lf m z s‖ ≤ M₁' := (hM₁ z (by simpa using hz')).trans (le_max_left _ _)
  set Y := |z.im|⁻¹ ^ J
  have hY : 0 ≤ Y := by positivity
  obtain ⟨-, k2⟩ := fl_spec m n lam him
  have k3 : fl m n lam z =ᶠ[𝓝 (s : ℂ)] gs m n z := eventuallyEq_of_mem (isOpen_H2.mem_nhds hsm) k2
  refine dat_le ?_ ?_
  · rw [k2 hsm, gs, norm_mul]
    calc _ ≤ M' * (S₁ * Y) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ M' * (M₁' * S₁ + V * S₂) * Y := by positivity
        nlinarith
  · rw [k3.deriv_eq, (hasDerivAt_gs m n z hsR (uu_lt hsm)).deriv, norm_mul]
    have h3 : ‖gs' m n z s‖ ≤ M₁' * (S₁ * Y) + V * (S₂ * Y) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      gcongr
    calc _ ≤ M' * (M₁' * (S₁ * Y) + V * (S₂ * Y)) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ M' * S₁ * Y := by positivity
        nlinarith

end PhaseRule.Connection
