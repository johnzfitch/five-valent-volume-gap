/-
"Hearing the Four Outer Spins" (`phase/inverse.tex`), Proposition 4.1: at `ρ = 0` the trace over a period is `2 cos πκ` for `E = κ² / 4`, and for small
`ρ > 0` the equation `Δ(E, ρ) = 2 cos πκ` has a solution near `κ² / 4`.
-/
import HearingSpins.PeriodDefs
import PhaseRule.ConnectionAssemble

namespace HearingSpins.Period

open Complex Filter Topology Set PhaseRule PhaseRule.Connection

variable {m n lam ρ : ℝ} {E : ℂ}

/-- One solution with a multiplier gives the trace. -/
theorem trace_of_mult {s : ℝ} (hs : 0 < s) {f : ℂ → ℂ} {μ : ℂ} (hf : Sol (qL m n lam ρ E) f) (hμ : HasMultiplier μ f) (h0 : (f s, deriv f s) ≠ 0) :
    μ * TR m n lam hs ρ E = μ ^ 2 + 1 := by
  have hsm := real_mem hs
  obtain ⟨h1, h2, h3⟩ := fund_spec m n lam hs ρ E 1 0
  obtain ⟨k1, k2, k3⟩ := fund_spec m n lam hs ρ E 0 1
  have hdet := wronskian_const isOpen_RH convex_RH.isPreconnected h1.1 k1.1 h1.2 k1.2 (per_mem hsm) hsm
  rw [h2, h3, k2, k3] at hdet
  obtain ⟨a1, a2⟩ := fund_comb hs hf
  rw [show f (s + per) = μ * f s from hμ _ hsm] at a1
  rw [mult_deriv hμ hsm] at a2
  unfold TR
  set a := fund m n lam hs ρ E 1 0 (s + per)
  set b := fund m n lam hs ρ E 0 1 (s + per)
  set c := deriv (fund m n lam hs ρ E 1 0) (s + per)
  set d := deriv (fund m n lam hs ρ E 0 1) (s + per)
  by_cases hx : f s = 0
  · have hy : deriv f s ≠ 0 := fun hy => h0 (by rw [hx, hy]; rfl)
    refine mul_left_cancel₀ hy ?_
    linear_combination (a - μ) * a2 - c * a1 + deriv f s * hdet
  · refine mul_left_cancel₀ hx ?_
    linear_combination (d - μ) * a1 - b * a2 + f s * hdet

theorem exists_mu (T : ℂ) : ∃ μ : ℂ, μ ≠ 0 ∧ T = μ + μ⁻¹ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (T ^ 2 / 4 - 1) (n := 2) two_pos
  have h1 : (T / 2 + r) * (T / 2 - r) = 1 := by linear_combination -hr
  have h2 : T / 2 + r ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨T / 2 + r, h2, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right h1]; ring

/-- The trace does not depend on the base point. -/
theorem trace_base {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') : TR m n lam hs ρ E = TR m n lam hs' ρ E := by
  obtain ⟨μ, h1, h2⟩ := exists_mu (TR m n lam hs ρ E)
  obtain ⟨f, hf, hm, h0⟩ := exists_multiplier hs h1 h2
  have h3 := trace_of_mult hs hf hm h0
  have h4 := trace_of_mult hs' hf hm (data_ne (qL_diff m n lam ρ E) hf (real_mem hs) (real_mem hs') h0)
  exact mul_left_cancel₀ h1 (h3.trans h4.symm)

/-- On the segment over `s` the coefficient at `ρ = 0` is close to `E` for large `s`. -/
theorem coeff_far (m n lam : ℝ) (E : ℂ) {s : ℝ} (hs : 0 < Real.sinh s - 1) {w : ℂ} (hw : w ∈ segment ℝ (s : ℂ) (s + per)) :
    ‖qL m n lam 0 E w - E‖ ≤ (|1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|) / (Real.sinh s - 1) := by
  have hre : w.re = s := by
    rw [segment_eq_image'] at hw
    obtain ⟨t, -, rfl⟩ := hw
    simp [per]
  have hs0 : 0 ≤ Real.sinh s := by linarith
  have hc : Real.sinh s ≤ ‖cosh w‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [← normSq_eq_norm_sq, normSq_apply]
    rw [show w = (s : ℂ) + w.im * I by rw [← hre]; exact (re_add_im w).symm, cosh_add, cosh_mul_I, sinh_mul_I]
    rw [← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
    simp only [add_im, mul_im, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_add, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    have h1 := Real.cosh_sq s
    have h2 := Real.sin_sq_add_cos_sq w.im
    nlinarith [sq_nonneg (Real.cos w.im), sq_nonneg (Real.sinh s)]
  have h1 : Real.sinh s - 1 ≤ ‖cosh w - 1‖ := by have := norm_sub_norm_le (cosh w) 1; rw [norm_one] at this; linarith
  have h2 : Real.sinh s - 1 ≤ ‖cosh w + 1‖ := by have := norm_sub_norm_le (cosh w) (-1); rw [norm_neg, norm_one, sub_neg_eq_add] at this; linarith
  have e : qL m n lam 0 E w - E = -(((1 - 4 * m ^ 2 : ℝ) : ℂ) / (cosh w - 1)) / 8 - ((4 * n ^ 2 - 1 : ℝ) : ℂ) / (cosh w + 1) / 8 := by
    unfold qL coeff; push_cast; ring
  rw [e, add_div]
  have h8 : ‖(8 : ℂ)‖ = 8 := by simp
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_neg, norm_div, norm_real, Real.norm_eq_abs, h8]
    calc |1 - 4 * m ^ 2| / ‖cosh w - 1‖ / 8 ≤ |1 - 4 * m ^ 2| / ‖cosh w - 1‖ := div_le_self (by positivity) (by norm_num)
      _ ≤ _ := by gcongr
  · rw [norm_div, norm_div, norm_real, Real.norm_eq_abs, h8]
    calc |4 * n ^ 2 - 1| / ‖cosh w + 1‖ / 8 ≤ |4 * n ^ 2 - 1| / ‖cosh w + 1‖ := div_le_self (by positivity) (by norm_num)
      _ ≤ _ := by gcongr

/-- The free equation. -/
theorem free_sol {z : ℂ} (hz : z ≠ 0) (s : ℝ) :
    Sol (fun _ => z ^ 2 / 4) (fun w => cosh (z / 2 * (w - s))) ∧ Sol (fun _ => z ^ 2 / 4) (fun w => 2 / z * sinh (z / 2 * (w - s))) ∧
      (∀ w, deriv (fun w => cosh (z / 2 * (w - s))) w = z / 2 * sinh (z / 2 * (w - s))) ∧ ∀ w, deriv (fun w => 2 / z * sinh (z / 2 * (w - s))) w = cosh (z / 2 * (w - s)) := by
  have h0 : ∀ w : ℂ, HasDerivAt (fun w : ℂ => z / 2 * (w - s)) (z / 2) w := fun w => by simpa using ((hasDerivAt_id w).sub_const (s : ℂ)).const_mul (z / 2)
  have h1 : ∀ w, HasDerivAt (fun w => cosh (z / 2 * (w - s))) (z / 2 * sinh (z / 2 * (w - s))) w := fun w => (h0 w).ccosh.congr_deriv (mul_comm _ _)
  have h2 : ∀ w, HasDerivAt (fun w => sinh (z / 2 * (w - s))) (z / 2 * cosh (z / 2 * (w - s))) w := fun w => (h0 w).csinh.congr_deriv (mul_comm _ _)
  have h3 : ∀ w, HasDerivAt (fun w => 2 / z * sinh (z / 2 * (w - s))) (cosh (z / 2 * (w - s))) w := fun w => ((h2 w).const_mul (2 / z)).congr_deriv (by field_simp)
  have d1 := funext fun w => (h1 w).deriv
  have d3 := funext fun w => (h3 w).deriv
  refine ⟨⟨fun w _ => (h1 w).differentiableAt.differentiableWithinAt, fun w _ => ?_⟩, ⟨fun w _ => (h3 w).differentiableAt.differentiableWithinAt, fun w _ => ?_⟩,
    fun w => (h1 w).deriv, fun w => (h3 w).deriv⟩
  · rw [d1, ((h2 w).const_mul (z / 2)).deriv]; ring
  · rw [d3, (h1 w).deriv]; field_simp; ring

/-- **The trace at `ρ = 0`.** -/
theorem trace_free (m n lam : ℝ) {z : ℂ} (hz : z ≠ 0) {s₀ : ℝ} (hs₀ : 0 < s₀) : TR m n lam hs₀ 0 (z ^ 2 / 4) = 2 * cos (Real.pi * z) := by
  set c := |1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|
  have hc : 0 ≤ c := by positivity
  set M := ‖z ^ 2 / 4‖ + 1
  have hM : 0 ≤ M := by positivity
  have hsinh : Tendsto (fun s : ℝ => Real.sinh s - 1) atTop atTop := tendsto_atTop_add_const_right _ _
    (tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun x hx => Real.self_le_sinh_iff.2 hx) tendsto_id)
  have hd : Tendsto (fun s : ℝ => c / (Real.sinh s - 1)) atTop (𝓝 0) := hsinh.const_div_atTop c
  have hlim : Tendsto (fun s : ℝ => 2 * (gc ‖per‖ M ^ 2 * (0 + c / (Real.sinh s - 1) * 1))) atTop (𝓝 0) := by
    simpa using (((hd.mul_const 1).const_add 0).const_mul (gc ‖per‖ M ^ 2)).const_mul 2
  refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (ge_of_tendsto hlim ?_) (norm_nonneg _)))
  filter_upwards [eventually_gt_atTop 0, hsinh.eventually_gt_atTop 0, hd.eventually (gt_mem_nhds one_pos)] with s hs h1 h2
  rw [trace_base hs₀ hs]
  have hsm := real_mem hs
  obtain ⟨a1, a2, a3, a4⟩ := free_sol hz s
  obtain ⟨u1, u2, u3⟩ := fund_spec m n lam hs 0 (z ^ 2 / 4) 1 0
  obtain ⟨v1, v2, v3⟩ := fund_spec m n lam hs 0 (z ^ 2 / 4) 0 1
  have hseg : ∀ w ∈ segment ℝ (s : ℂ) (s + per), ‖qL m n lam 0 (z ^ 2 / 4) w - z ^ 2 / 4‖ ≤ c / (Real.sinh s - 1) := fun w hw => coeff_far m n lam _ h1 hw
  have hb : ∀ w ∈ segment ℝ (s : ℂ) (s + per), ‖qL m n lam 0 (z ^ 2 / 4) w‖ ≤ M := fun w hw => by
    have := norm_add_le (qL m n lam 0 (z ^ 2 / 4) w - z ^ 2 / 4) (z ^ 2 / 4)
    rw [sub_add_cancel] at this
    linarith [hseg w hw]
  have hb' : ∀ w ∈ segment ℝ (s : ℂ) (s + per), ‖(fun _ => z ^ 2 / 4 : ℂ → ℂ) w‖ ≤ M := fun w _ => by simp only [M]; linarith
  have key : ∀ {F G : ℂ → ℂ}, Sol (qL m n lam 0 (z ^ 2 / 4)) F → Sol (fun _ => z ^ 2 / 4) G → F s = G s → deriv F s = deriv G s → dat G s ≤ 1 →
      dat (fun w => F w - G w) (s + per) ≤ gc ‖per‖ M ^ 2 * (0 + c / (Real.sinh s - 1) * 1) := fun {F G} hF hG e1 e2 e3 => by
    have h5 := sol_diff hF hG hsm (per_mem hsm) hM (by positivity) hb hb' hseg (right_mem_segment ℝ _ _)
    have h6 : dat (fun w => F w - G w) s = 0 := by unfold dat; beta_reduce; rw [deriv_sub' hF.1 hG.1 hsm, e1, e2]; simp
    rw [h6, add_sub_cancel_left] at h5
    refine h5.trans ?_
    gcongr
  have b1 := key u1 a1 (by rw [u2]; simp) (by rw [u3, a3]; simp) (dat_le (by simp) (by rw [a3]; simp))
  have b2 := key v1 a2 (by rw [v2]; simp) (by rw [v3, a4]; simp) (dat_le (by simp) (by rw [a4]; simp))
  have e0 : z / 2 * (s + per - s) = Real.pi * z * I := by unfold per; ring
  have b3 := (norm_le_dat _ _).trans b1
  have b4 := (norm_deriv_le_dat _ _).trans b2
  rw [deriv_sub' v1.1 a2.1 (per_mem hsm), a4, e0, cosh_mul_I] at b4
  rw [e0, cosh_mul_I] at b3
  unfold TR
  calc _ = ‖(fund m n lam hs 0 (z ^ 2 / 4) 1 0 (s + per) - cos (Real.pi * z)) + (deriv (fund m n lam hs 0 (z ^ 2 / 4) 0 1) (s + per) - cos (Real.pi * z))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

end HearingSpins.Period
