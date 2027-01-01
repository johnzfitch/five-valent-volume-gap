/-
"Which Wave at Zero?" (`masses.tex`), Section 2: an analytic function on the real line with values on the unit circle is `e^{2iθ}` with an analytic `θ`.
-/
import Mathlib

namespace ZeroWaves.Lift

open Complex Metric Set Filter Topology

/-- `θ` is near every real point the restriction of a holomorphic function. -/
def IsHol (θ : ℝ → ℝ) : Prop := ∀ σ₀ : ℝ, ∃ δ > 0, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball (σ₀ : ℂ) δ) ∧ ∀ σ : ℝ, (σ : ℂ) ∈ ball (σ₀ : ℂ) δ → H σ = θ σ

theorem IsHol.analyticAt {θ : ℝ → ℝ} (h : IsHol θ) (σ₀ : ℝ) : AnalyticAt ℝ θ σ₀ := by
  obtain ⟨δ, hδ, H, h1, h2⟩ := h σ₀
  have h3 : AnalyticAt ℂ H σ₀ := (h1.analyticOnNhd isOpen_ball) _ (mem_ball_self hδ)
  have h4 : AnalyticAt ℝ (fun σ : ℝ => (H σ).re) σ₀ :=
    (reCLM.analyticAt _).comp (h3.restrictScalars.comp (ofRealCLM.analyticAt σ₀))
  refine h4.congr ?_
  filter_upwards [(continuous_ofReal.isOpen_preimage _ isOpen_ball).mem_nhds (mem_ball_self hδ : (σ₀ : ℂ) ∈ ball (σ₀ : ℂ) δ)] with σ hσ
  rw [h2 σ hσ, ofReal_re]

theorem exists_lift {w : ℂ → ℂ} (hw : ∀ σ : ℝ, AnalyticAt ℂ w σ) (h1 : ∀ σ : ℝ, ‖w σ‖ = 1) :
    ∃ θ : ℝ → ℝ, IsHol θ ∧ ∀ σ : ℝ, exp (2 * θ σ * I) = w σ := by
  have hne : ∀ σ : ℝ, w σ ≠ 0 := fun σ h => by simpa [h] using h1 σ
  set L : ℂ → ℂ := fun ζ => deriv w ζ / (2 * I * w ζ) with hL
  have hLa : ∀ σ : ℝ, AnalyticAt ℂ L σ := fun σ => (hw σ).deriv.div (analyticAt_const.mul (hw σ)) (by simp [hne σ])
  have hLc : Continuous fun σ : ℝ => L σ := continuous_iff_continuousAt.2 fun σ => (hLa σ).continuousAt.comp continuous_ofReal.continuousAt
  set c : ℂ := log (w (0 : ℝ)) / (2 * I) with hc
  set T : ℝ → ℂ := fun σ => c + ∫ s in (0 : ℝ)..σ, L s with hT
  have hTd : ∀ σ : ℝ, HasDerivAt T (L σ) σ := fun σ => (intervalIntegral.integral_hasDerivAt_right (hLc.intervalIntegrable _ _)
    (hLc.stronglyMeasurableAtFilter _ _) hLc.continuousAt).const_add c
  have hwd : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => w σ) (deriv w σ) σ := fun σ => (hw σ).differentiableAt.hasDerivAt.comp_ofReal
  have key : ∀ σ : ℝ, exp (-(2 * I * T σ)) * w σ = 1 := by
    have hd : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => exp (-(2 * I * T σ)) * w σ) 0 σ := fun σ => by
      refine ((((hTd σ).const_mul (2 * I)).neg.cexp).mul (hwd σ)).congr_deriv ?_
      simp only [hL, Pi.neg_apply]
      field_simp [hne σ]
      ring
    intro σ
    have h2 := is_const_of_deriv_eq_zero (fun σ => (hd σ).differentiableAt) (fun σ => (hd σ).deriv) σ 0
    rw [h2]
    simp only [hT, intervalIntegral.integral_same, add_zero, hc]
    rw [mul_div_cancel₀ _ (by simp), exp_neg, exp_log (hne 0), inv_mul_cancel₀ (hne 0)]
  have key2 : ∀ σ : ℝ, exp (2 * I * T σ) = w σ := fun σ => by
    have := key σ
    rw [exp_neg, inv_mul_eq_one₀ (exp_ne_zero _)] at this
    exact this
  have him : ∀ σ, (T σ).im = 0 := fun σ => by
    have h3 := h1 σ
    rw [← key2, norm_exp, Real.exp_eq_one_iff] at h3
    simp at h3
    linarith
  have hre : ∀ σ, ((T σ).re : ℂ) = T σ := fun σ => Complex.ext (by simp) (by simp [him σ])
  refine ⟨fun σ => (T σ).re, fun σ₀ => ?_, fun σ => ?_⟩
  · obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hLa σ₀).eventually_analyticAt
    have h4 : DifferentiableOn ℂ L (ball (σ₀ : ℂ) δ) := fun ζ hζ => (hb ζ hζ).differentiableAt.differentiableWithinAt
    obtain ⟨G, hG⟩ := h4.isExactOn_ball
    refine ⟨δ, hδ, fun ζ => G ζ - G σ₀ + T σ₀, fun ζ hζ => (((hG ζ hζ).sub_const _).add_const _).differentiableAt.differentiableWithinAt, fun σ hσ => ?_⟩
    have hset : IsPreconnected {s : ℝ | (s : ℂ) ∈ ball (σ₀ : ℂ) δ} := by
      have : {s : ℝ | (s : ℂ) ∈ ball (σ₀ : ℂ) δ} = ball σ₀ δ := by
        ext s; simp [Complex.dist_eq, ← ofReal_sub, Real.dist_eq]
      rw [this]; exact (convex_ball _ _).isPreconnected
    have hop : IsOpen {s : ℝ | (s : ℂ) ∈ ball (σ₀ : ℂ) δ} := isOpen_ball.preimage continuous_ofReal
    have hz : ∀ s ∈ {s : ℝ | (s : ℂ) ∈ ball (σ₀ : ℂ) δ}, HasDerivAt (fun s : ℝ => G s - G σ₀ + T σ₀ - T s) 0 s := fun s hs =>
      ((((hG s hs).comp_ofReal.sub_const _).add_const _).sub (hTd s)).congr_deriv (sub_self _)
    have h5 := hop.is_const_of_deriv_eq_zero hset (fun s hs => (hz s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hz s hs).deriv) hσ
      (show σ₀ ∈ _ from mem_ball_self hδ)
    simp only [sub_self, zero_add] at h5
    rw [hre]; exact sub_eq_zero.1 h5
  · rw [← key2, hre]; congr 1; ring

end ZeroWaves.Lift
