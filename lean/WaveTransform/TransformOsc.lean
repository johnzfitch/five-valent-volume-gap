/-
The transform, part 25: the masses of the free coefficients of a far mover on `|σ| ≤ S` tend to `R ∫ ‖η̂‖²` over `|x| ≤ S / R`: Plancherel and the Riemann–Lebesgue lemma.
-/
import WaveTransform.TransformFour

namespace WaveTransform.Four

open MeasureTheory Set Filter Topology

variable {η θ : ℝ → ℝ} {ε R b : ℝ}

/-- The free coefficient of a mover, up to a constant. -/
noncomputable def fc (η θ : ℝ → ℝ) (ε R τ σ : ℝ) : ℝ := ∫ y, η (y - R * τ) * (Real.sin (σ / R * y + θ σ) + ε * Real.cos (σ / R * y + θ σ))

theorem eta_bd (hη : Continuous η) (h0 : ∀ y, b < |y| → η y = 0) : ∃ B, Bd (fun y => (η y : ℂ)) B := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -b) (b := b)).exists_bound_of_continuousOn hη.continuousOn
  refine ⟨max b |M|, by have := hη.measurable; fun_prop, fun x => ?_, fun x hx => by rw [h0 x ((le_max_left _ _).trans_lt hx), Complex.ofReal_zero]⟩
  rw [Complex.norm_real]
  by_cases hx : |x| ≤ b
  · exact (hM x (abs_le.1 hx)).trans ((le_abs_self M).trans (le_max_right _ _))
  · rw [h0 x (not_le.1 hx), norm_zero]; positivity

theorem wave_cont {f : ℝ → ℂ} {B : ℝ} (h : Bd f B) : Continuous (wave f) := by
  have : wave f = fun y => FourierTransform.fourier f (-(2 * Real.pi)⁻¹ * y) := funext (wave_eq f)
  rw [this]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) h.int).comp (by fun_prop)

/-- The complex form. -/
theorem fc_eq (hη : Continuous η) (h0 : ∀ y, b < |y| → η y = 0) (hR : R ≠ 0) (τ σ : ℝ) :
    fc η θ ε R τ σ = (Complex.exp ((σ * τ + θ σ : ℝ) * Complex.I) * ((ε : ℂ) - Complex.I) * wave (fun y => (η y : ℂ)) (σ / R)).re := by
  obtain ⟨B, hB⟩ := eta_bd hη h0
  have i : Integrable fun y => Complex.exp ((y * (σ / R) : ℝ) * Complex.I) * (η y : ℂ) := hB.int.bdd_mul (c := 1) (by fun_prop) (.of_forall fun s => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [fc, ← integral_add_right_eq_self _ (R * τ), wave, ← integral_const_mul, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ (i.const_mul _)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Complex.reCLM_apply, add_sub_cancel_right]
  rw [show σ / R * (y + R * τ) + θ σ = (σ * τ + θ σ) + y * (σ / R) by field_simp; ring,
    show Complex.exp ((σ * τ + θ σ : ℝ) * Complex.I) * ((ε : ℂ) - Complex.I) * (Complex.exp ((y * (σ / R) : ℝ) * Complex.I) * (η y : ℂ)) =
      (η y : ℂ) * (Complex.exp (((σ * τ + θ σ) + y * (σ / R) : ℝ) * Complex.I) * ((ε : ℂ) - Complex.I)) by
      rw [show (((σ * τ + θ σ) + y * (σ / R) : ℝ) : ℂ) * Complex.I = (σ * τ + θ σ : ℝ) * Complex.I + (y * (σ / R) : ℝ) * Complex.I by push_cast; ring, Complex.exp_add]; ring,
    Complex.re_ofReal_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, Complex.sub_im, Complex.ofReal_im, Complex.I_im]
  ring

theorem osc (hη : Continuous η) (h0 : ∀ y, b < |y| → η y = 0) (hθ : Continuous θ) (hε : ε * ε = 1) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S > 0, ∀ᶠ τ in atTop, 2 * Real.pi * R * (∫ y, η y ^ 2) - δ ≤ ∫ σ in Icc (-S) S, fc η θ ε R τ σ ^ 2 := by
  obtain ⟨B, hB⟩ := eta_bd hη h0
  set P : ℝ → ℂ := fun σ => wave (fun y => (η y : ℂ)) (σ / R) with hP
  have cP : Continuous P := (wave_cont hB).comp (by fun_prop)
  obtain ⟨i, e⟩ := plancherel hB
  have iP : Integrable fun σ => ‖P σ‖ ^ 2 := i.comp_div hR.ne'
  have eP : ∫ σ, ‖P σ‖ ^ 2 = 2 * Real.pi * R * ∫ y, η y ^ 2 := by
    rw [hP, Measure.integral_comp_div (fun y => ‖wave (fun y => (η y : ℂ)) y‖ ^ 2), e, abs_of_pos hR, smul_eq_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  -- the choice of `S`
  have t : Tendsto (fun S : ℝ => ∫ σ in (-S)..S, ‖P σ‖ ^ 2) atTop (𝓝 (2 * Real.pi * R * ∫ y, η y ^ 2)) := by
    rw [← eP]; exact intervalIntegral_tendsto_integral iP tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨S, h1, hS⟩ := ((t.eventually_const_lt (show 2 * Real.pi * R * (∫ y, η y ^ 2) - δ / 2 < _ by linarith)).and (eventually_gt_atTop 0)).exists
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at h1
  refine ⟨S, hS, ?_⟩
  -- the oscillating part
  set q : ℝ → ℂ := fun σ => (Complex.exp ((θ σ : ℝ) * Complex.I) * ((ε : ℂ) - Complex.I) * P σ) ^ 2 with hq
  have cq : Continuous q := by fun_prop
  have r := ((riemann ((Icc (-S) S).indicator q)).mono_left atTop_le_cocompact).comp (tendsto_id.const_mul_atTop two_pos)
  have r2 := (Complex.continuous_re.tendsto 0).comp r
  simp only [Function.comp_def, id, Complex.zero_re] at r2
  filter_upwards [r2.eventually_const_lt (show -δ < 0 by linarith)] with τ hτ
  have ptw : ∀ σ, fc η θ ε R τ σ ^ 2 = ‖P σ‖ ^ 2 + (Complex.exp ((σ * (2 * τ) : ℝ) * Complex.I) * q σ).re / 2 := fun σ => by
    rw [fc_eq hη h0 hR.ne']
    set z := Complex.exp ((σ * τ + θ σ : ℝ) * Complex.I) * ((ε : ℂ) - Complex.I) * P σ with hz
    have z1 : Complex.exp ((σ * (2 * τ) : ℝ) * Complex.I) * q σ = z ^ 2 := by
      rw [hz, hq, show ((σ * τ + θ σ : ℝ) : ℂ) * Complex.I = (σ * τ : ℝ) * Complex.I + (θ σ : ℝ) * Complex.I by push_cast; ring, Complex.exp_add,
        show ((σ * (2 * τ) : ℝ) : ℂ) * Complex.I = (σ * τ : ℝ) * Complex.I + (σ * τ : ℝ) * Complex.I by push_cast; ring, Complex.exp_add]
      ring
    have z2 : ‖z‖ ^ 2 = 2 * ‖P σ‖ ^ 2 := by
      have : ‖(ε : ℂ) - Complex.I‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; linarith
      rw [hz, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_pow, this]
    have z3 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have z4 : (z ^ 2).re = z.re * z.re - z.im * z.im := by rw [sq, Complex.mul_re]
    rw [z1, z4]
    change z.re ^ 2 = _
    nlinarith
  have e2 : (wave ((Icc (-S) S).indicator q) (2 * τ)).re = ∫ σ in Icc (-S) S, (Complex.exp ((σ * (2 * τ) : ℝ) * Complex.I) * q σ).re := by
    have : ∀ σ, Complex.exp ((σ * (2 * τ) : ℝ) * Complex.I) * (Icc (-S) S).indicator q σ = (Icc (-S) S).indicator (fun σ => Complex.exp ((σ * (2 * τ) : ℝ) * Complex.I) * q σ) σ := fun σ => by
      by_cases h : σ ∈ Icc (-S) S
      · simp only [indicator_of_mem h]
      · simp only [indicator_of_notMem h, mul_zero]
    simp only [wave, this]
    rw [integral_indicator measurableSet_Icc, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ (Continuous.integrableOn_Icc (by fun_prop))]
    rfl
  rw [e2] at hτ
  simp only [ptw]
  have i1 : IntegrableOn (fun σ => (Complex.exp ((σ * (2 * τ) : ℝ) * Complex.I) * q σ).re / 2) (Icc (-S) S) :=
    Continuous.integrableOn_Icc ((Complex.continuous_re.comp (by fun_prop)).div_const 2)
  rw [integral_add iP.integrableOn i1, integral_div]
  linarith

/-- Bound of the free coefficients. -/
theorem fc_le (hη : Continuous η) (h0 : ∀ y, b < |y| → η y = 0) (hε : ε * ε = 1) (hR : R ≠ 0) (τ σ : ℝ) : |fc η θ ε R τ σ| ≤ 2 * ∫ y, |η y| := by
  rw [fc_eq hη h0 hR]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine mul_le_mul ?_ ((wave_le _ _).trans (le_of_eq (by simp only [Complex.norm_real, Real.norm_eq_abs]))) (norm_nonneg _) zero_le_two
  refine (norm_sub_le _ _).trans ?_
  have : |ε| = 1 := by
    have h1 := abs_mul_abs_self ε
    rw [hε] at h1
    nlinarith [abs_nonneg ε]
  rw [Complex.norm_real, Real.norm_eq_abs, this, Complex.norm_I]; norm_num

end WaveTransform.Four
