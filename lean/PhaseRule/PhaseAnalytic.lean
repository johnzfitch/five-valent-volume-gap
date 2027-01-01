/-
The derivative of the phase extends to an even real analytic function on the whole line, and the phase itself to an odd one. At a zero or a pole
of `Q` the logarithmic derivative has the part `e / (ip)`, whose real part is zero.
-/
import PhaseRule.PhaseOrder

namespace PhaseRule.PhaseAux

open Complex Filter Topology

/-- `h` is near `x` the real part of a holomorphic function. -/
def IsRe (h : ℝ → ℝ) (x : ℝ) : Prop := ∃ H : ℂ → ℂ, AnalyticAt ℂ H x ∧ ∀ᶠ p : ℝ in 𝓝 x, h p = (H p).re

lemma IsRe.analyticAt {h : ℝ → ℝ} {x : ℝ} (hx : IsRe h x) : AnalyticAt ℝ h x := by
  obtain ⟨H, h1, h2⟩ := hx
  have h3 : AnalyticAt ℝ (H ∘ fun p : ℝ => (p : ℂ)) x := AnalyticAt.comp (h1.restrictScalars (𝕜 := ℝ)) (ofRealCLM.analyticAt x)
  have h4 : AnalyticAt ℝ (fun p : ℝ => (H p).re) x := AnalyticAt.comp (g := re) (f := H ∘ fun p : ℝ => (p : ℂ)) (reCLM.analyticAt _) h3
  exact h4.congr (h2.mono fun p hp => hp.symm)

/-- A primitive of a function that is everywhere the real part of a holomorphic function is analytic. -/
lemma analyticAt_primitive {g h : ℝ → ℝ} (hh : ∀ x, IsRe h x) (hg : ∀ x, HasDerivAt g (h x) x) (x : ℝ) : AnalyticAt ℝ g x := by
  obtain ⟨H, h1, h2⟩ := hh x
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually_analyticAt.and
    (Filter.eventually_true _ : ∀ᶠ _ : ℂ in 𝓝 (x : ℂ), True))
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 h2
  obtain ⟨F, hF⟩ := DifferentiableOn.isExactOn_ball (f := H) (c := x) (r := ε)
    fun z hz => (h3 z hz).1.differentiableAt.differentiableWithinAt
  have hFa : AnalyticAt ℂ F x := DifferentiableOn.analyticAt (s := Metric.ball (x : ℂ) ε)
    (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt) (Metric.ball_mem_nhds _ hε)
  have h5 : AnalyticAt ℝ (fun p : ℝ => (F p).re) x := IsRe.analyticAt ⟨F, hFa, Eventually.of_forall fun p => rfl⟩
  have hρ : 0 < min ε δ := lt_min hε hδ
  have h6 : ∀ p ∈ Metric.ball x (min ε δ), HasDerivAt (fun p : ℝ => g p - (F p).re) 0 p := fun p hp => by
    have hp1 : (p : ℂ) ∈ Metric.ball (x : ℂ) ε := by
      rw [Metric.mem_ball, Complex.dist_eq, ← ofReal_sub, Complex.norm_real]
      exact (Metric.mem_ball.1 hp).trans_le (min_le_left _ _)
    have h7 : HasDerivAt (fun p : ℝ => (F p).re) (H p).re p := (hF p hp1).real_of_complex
    have h8 := (hg p).sub h7
    rwa [h4 p (Metric.ball_subset_ball (min_le_right _ _) hp), sub_self] at h8
  obtain ⟨a, ha⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball x (min ε δ)).isPreconnected
    (fun p hp => (h6 p hp).differentiableAt.differentiableWithinAt) fun p hp => (h6 p hp).deriv
  refine (h5.add (analyticAt_const (v := a))).congr ?_
  filter_upwards [Metric.ball_mem_nhds x hρ] with p hp
  have := ha p hp
  simp only [Pi.add_apply]
  linarith

lemma analyticAt_line (r : ℝ) (x : ℂ) : AnalyticAt ℂ (fun p : ℂ => (r : ℂ) + p * I) x := by fun_prop

variable (D : Fin 3 → ℝ) (r : ℝ)

lemma isRe_phaseDeriv {x : ℝ} (hx : x ≠ 0) : IsRe (phaseDeriv D r) x := by
  refine ⟨logDeriv (bigQ D) ∘ fun p : ℂ => (r : ℂ) + p * I, AnalyticAt.comp (analyticAt_logDeriv_bigQ D (by simpa using hx))
    (analyticAt_line r x), Eventually.of_forall fun p => rfl⟩

/-- At `p = 0` the derivative of the phase agrees, off the point itself, with the real part of a holomorphic function. -/
lemma phaseDeriv_near_zero : ∃ H : ℂ → ℂ, AnalyticAt ℂ H (0 : ℝ) ∧ ∀ᶠ p : ℝ in 𝓝[≠] 0, phaseDeriv D r p = (H p).re := by
  obtain ⟨h1, h2⟩ := order_bigQ D r
  obtain ⟨k, hk, hk0, h3⟩ := (meromorphicOrderAt_eq_int_iff h1).1 h2
  generalize orderQ D r = e at h3
  have hline : ((r : ℂ) + ((0 : ℝ) : ℂ) * I) = r := by simp
  refine ⟨logDeriv k ∘ fun p : ℂ => (r : ℂ) + p * I, AnalyticAt.comp (by rw [hline]; exact hk.deriv.div hk hk0) (analyticAt_line r _), ?_⟩
  have h4 : ∀ᶠ z in 𝓝[≠] (r : ℂ), logDeriv (bigQ D) z = e / (z - r) + logDeriv k z := by
    filter_upwards [logDeriv_congr_nhdsNE h3, self_mem_nhdsWithin, nhdsWithin_le_nhds hk.eventually_analyticAt,
      nhdsWithin_le_nhds (hk.continuousAt.eventually_ne hk0)] with z hz hzr hka hkz
    have hzr' : z - r ≠ 0 := sub_ne_zero.2 hzr
    have h5 : DifferentiableAt ℂ (fun z : ℂ => (z - r) ^ e) z := (differentiableAt_id.sub_const _).zpow (Or.inl hzr')
    have h6 : logDeriv (fun z : ℂ => (z - r) ^ e) z = e / (z - r) := by
      rw [logDeriv_fun_zpow (f := fun z : ℂ => z - r) (by fun_prop), logDeriv_apply, deriv_sub_const, deriv_id'', mul_one_div]
    rw [hz]
    simp only [smul_eq_mul]
    rw [logDeriv_fun_mul (f := fun z : ℂ => (z - r) ^ e) z (zpow_ne_zero _ hzr') hkz h5 hka.differentiableAt, h6]
  have h7 : Tendsto (fun p : ℝ => (r : ℂ) + p * I) (𝓝[≠] 0) (𝓝[≠] (r : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun p : ℝ => (r : ℂ) + p * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp h
      have : (p : ℂ) = 0 := by simpa using h
      exact hp (by exact_mod_cast this)
  filter_upwards [h7.eventually h4] with p hp
  have h8 : ((e : ℂ) / ((r : ℂ) + p * I - r)).re = 0 := by
    rw [add_sub_cancel_left, div_re]
    simp
  rw [phaseDeriv, hp, add_re, h8, zero_add, Function.comp]

/-- The even analytic extension of `φ_r'`. -/
lemma exists_even_extension : ∃ h : ℝ → ℝ, (∀ x, IsRe h x) ∧ (∀ x, h (-x) = h x) ∧ ∀ x, x ≠ 0 → h x = phaseDeriv D r x := by
  obtain ⟨H, h1, h2⟩ := phaseDeriv_near_zero D r
  refine ⟨Function.update (phaseDeriv D r) 0 (H (0 : ℝ)).re, fun x => ?_, fun x => ?_, fun x hx => Function.update_of_ne hx _ _⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · refine ⟨H, h1, ?_⟩
      rw [eventually_nhdsWithin_iff] at h2
      filter_upwards [h2] with p hp
      rcases eq_or_ne p 0 with rfl | hp0
      · rw [Function.update_self]
      · rw [Function.update_of_ne hp0, hp hp0]
    · obtain ⟨F, h3, h4⟩ := isRe_phaseDeriv D r hx
      refine ⟨F, h3, ?_⟩
      filter_upwards [h4, isOpen_ne.mem_nhds hx] with p hp hp0
      rw [Function.update_of_ne hp0, hp]
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [neg_zero]
    · rw [Function.update_of_ne hx, Function.update_of_ne (neg_ne_zero.2 hx), phaseDeriv_neg]

/-- The odd analytic extension of the phase, for all differences and frequencies. -/
theorem exists_odd_extension : ∃ g : ℝ → ℝ, (∀ p, AnalyticAt ℝ g p) ∧ (∀ p, g (-p) = -g p) ∧ (∀ p, phase D r p = g p) ∧
    ∀ p, p ≠ 0 → HasDerivAt g (phaseDeriv D r p) p := by
  obtain ⟨h, h1, h2, h3⟩ := exists_even_extension D r
  have hc : Continuous h := continuous_iff_continuousAt.2 fun x => (h1 x).analyticAt.continuousAt
  have hd : ∀ x, HasDerivAt (fun p => ∫ x in (0 : ℝ)..p, h x) (h x) x := fun x => hc.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  refine ⟨fun p => ∫ x in (0 : ℝ)..p, h x, analyticAt_primitive h1 hd, fun p => ?_, fun p => ?_, fun p hp => ?_⟩
  · have h4 := intervalIntegral.integral_comp_neg (a := 0) (b := p) h
    simp only [h2, neg_zero] at h4
    change ∫ x in (0 : ℝ)..(-p), h x = -∫ x in (0 : ℝ)..p, h x
    rw [h4, intervalIntegral.integral_symm]
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : ℝ)] with x hx _ using (h3 x hx).symm
  · rw [← h3 p hp]
    exact hd p

end PhaseRule.PhaseAux
