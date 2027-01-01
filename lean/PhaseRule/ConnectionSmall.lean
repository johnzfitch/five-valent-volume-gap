/-
Tools for `connection`: `c² L^N` is small for small `c`, `L = log (1 / c²)`; the number `e^{πiκ} - e^{-πiκ}`.
-/
import PhaseRule.ConnectionSide
import FreeEnd.Defs

namespace PhaseRule.Connection

open Filter Topology Set

theorem tendsto_len : Tendsto FreeEnd.len (𝓝[>] 0) atTop := by
  unfold FreeEnd.len
  refine Real.tendsto_log_atTop.comp ?_
  simp only [one_div]
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : Tendsto (fun c : ℝ => c ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have : (0 : ℝ) < c := hc
    exact pow_pos this 2

theorem sq_eq_exp_len {c : ℝ} (hc : 0 < c) : c ^ 2 = Real.exp (-FreeEnd.len c) := by
  unfold FreeEnd.len
  rw [one_div, Real.log_inv, neg_neg, Real.exp_log (by positivity)]

/-- Every finite set of smallness conditions holds for small `c`; here one condition at a time, as a filter statement. -/
theorem small (N : ℕ) (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ c in 𝓝[>] (0 : ℝ), K * (c ^ 2 * FreeEnd.len c ^ N) ≤ ε := by
  have h1 : Tendsto (fun c => K * (FreeEnd.len c ^ N * Real.exp (-FreeEnd.len c))) (𝓝[>] 0) (𝓝 (K * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp tendsto_len).const_mul K
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const hε, self_mem_nhdsWithin] with c hc h0
  rw [sq_eq_exp_len h0, mul_comm (Real.exp _)]
  exact hc

theorem exists_c₀ {P : ℝ → Prop} (h : ∀ᶠ c in 𝓝[>] (0 : ℝ), P c) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀, P c := by
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨u, hu, fun c hc => hs hc⟩

theorem norm_mu (z : ℂ) : ‖mu z‖ = Real.exp (-(Real.pi * z.im)) := by
  unfold mu
  rw [Complex.norm_exp]; congr 1; simp

/-- The two multipliers are separated by the imaginary part. -/
theorem mu_sep {z : ℂ} (hz : 0 < z.im) : 2 * Real.pi * z.im ≤ ‖mu z - mu (-z)‖ := by
  have hπ := Real.pi_pos
  have h1 := norm_sub_norm_le (mu (-z)) (mu z)
  rw [norm_sub_rev, norm_mu, norm_mu, Complex.neg_im] at h1
  refine le_trans ?_ h1
  set t := Real.pi * z.im with ht
  have ht0 : 0 < t := by positivity
  rw [show -(Real.pi * -z.im) = t by rw [ht]; ring]
  have h2 := Real.self_le_sinh_iff.2 ht0.le
  rw [Real.sinh_eq] at h2
  linarith

theorem mu_ne {z : ℂ} (hz : z.im ≠ 0) : mu z ≠ mu (-z) := by
  intro h
  rcases lt_or_gt_of_ne hz with h0 | h0
  · have h1 := mu_sep (z := -z) (by simpa using h0)
    rw [neg_neg, h, sub_self, norm_zero, Complex.neg_im] at h1
    nlinarith [Real.pi_pos]
  · have h1 := mu_sep h0
    rw [h, sub_self, norm_zero] at h1
    nlinarith [Real.pi_pos]

theorem mu_neg (z : ℂ) : mu (-z) = (mu z)⁻¹ := by unfold mu; rw [← Complex.exp_neg]; congr 1; ring

theorem hasDerivAt_mu (z : ℂ) : HasDerivAt mu (Real.pi * Complex.I * mu z) z := by
  have := ((hasDerivAt_id z).const_mul ((Real.pi : ℂ) * Complex.I)).cexp
  refine this.congr_deriv ?_
  simp only [mu, id]; ring

/-- The second order remainder of `μ + μ⁻¹`. -/
theorem mu_quad {κ : ℂ} {Z R : ℝ} (hR : 0 ≤ R) (hκ : ‖κ‖ + R ≤ Z) {a b : ℂ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ‖(mu (κ + a) + mu (-(κ + a)) - Real.pi * Complex.I * (mu κ - mu (-κ)) * a) - (mu (κ + b) + mu (-(κ + b)) - Real.pi * Complex.I * (mu κ - mu (-κ)) * b)‖ ≤
      2 * Real.pi ^ 2 * Real.exp (Real.pi * Z) * R * ‖a - b‖ := by
  have hπ := Real.pi_pos
  have hd : ∀ x : ℂ, HasDerivAt (fun x => mu (κ + x) + mu (-(κ + x)) - Real.pi * Complex.I * (mu κ - mu (-κ)) * x)
      (Real.pi * Complex.I * ((mu (κ + x) - mu κ) - (mu (-(κ + x)) - mu (-κ)))) x := fun x => by
    have h1 := (hasDerivAt_mu (κ + x)).comp_const_add κ x
    have h2 := (hasDerivAt_mu (-(κ + x))).comp x (((hasDerivAt_id x).const_add κ).neg)
    have h3 := (h1.add h2).sub ((hasDerivAt_id x).const_mul (Real.pi * Complex.I * (mu κ - mu (-κ))))
    refine h3.congr_deriv ?_
    ring
  refine (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le (f := fun x => mu (κ + x) + mu (-(κ + x)) - Real.pi * Complex.I * (mu κ - mu (-κ)) * x)
    (fun x _ => (hd x).differentiableAt) (fun x hx => ?_) (by simpa using hb) (by simpa using ha)
  have hx' : ‖x‖ ≤ R := by simpa using hx
  have k1 : ‖κ + x‖ ≤ Z := (norm_add_le _ _).trans (by linarith)
  have k2 : ‖κ‖ ≤ Z := by linarith
  rw [(hd x).deriv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hπ.le]
  have e1 := mu_lip k1 k2
  have e2 := mu_lip (z := -(κ + x)) (z₀ := -κ) (Z := Z) (by rwa [norm_neg]) (by rwa [norm_neg])
  rw [show κ + x - κ = x by ring] at e1
  rw [show -(κ + x) - -κ = -x by ring, norm_neg] at e2
  calc _ ≤ Real.pi * (Real.exp (Real.pi * Z) * (Real.pi * ‖x‖) + Real.exp (Real.pi * Z) * (Real.pi * ‖x‖)) := by
        gcongr; exact (norm_sub_le _ _).trans (add_le_add e1 e2)
    _ ≤ Real.pi * (Real.exp (Real.pi * Z) * (Real.pi * R) + Real.exp (Real.pi * Z) * (Real.pi * R)) := by gcongr
    _ = _ := by ring

end PhaseRule.Connection
