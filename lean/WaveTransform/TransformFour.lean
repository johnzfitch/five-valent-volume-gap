/-
The transform, part 13: Plancherel and Riemann-Lebesgue for bounded functions with compact support, and the identity behind the norm of a packet: the half line `y > 0` and the double integral
of `R sin (θ σ - θ τ) / (σ - τ)` give half of the whole line.
-/
import HalfStrip.FreeTailMulFour

namespace WaveTransform.Four

open MeasureTheory Set Filter Topology FourierTransform

/-- Bounded, measurable, zero outside `[-B, B]`. -/
structure Bd (f : ℝ → ℂ) (B : ℝ) : Prop where
  meas : AEStronglyMeasurable f volume
  le : ∀ x, ‖f x‖ ≤ B
  zero : ∀ x, B < |x| → f x = 0

variable {f : ℝ → ℂ} {B : ℝ}

theorem Bd.ind (h : Bd f B) : f = (Icc (-B) B).indicator f := by
  ext x
  by_cases hx : x ∈ Icc (-B) B
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, h.zero x (not_le.1 fun h' => hx (abs_le.1 h'))]

theorem Bd.memLp (h : Bd f B) (p : ENNReal) : MemLp f p volume := by
  rw [h.ind]
  have : IsFiniteMeasure (volume.restrict (Icc (-B) B)) := ⟨by simp⟩
  exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 (MemLp.of_bound h.meas.restrict B (.of_forall h.le))

theorem Bd.int (h : Bd f B) : Integrable f := memLp_one_iff_integrable.1 (h.memLp 1)

/-- `∫ f(σ) e^{iσy} dσ`. -/
noncomputable def wave (f : ℝ → ℂ) (y : ℝ) : ℂ := ∫ σ, Complex.exp ((σ * y : ℝ) * Complex.I) * f σ

theorem wave_eq (f : ℝ → ℂ) (y : ℝ) : wave f y = 𝓕 f (-(2 * Real.pi)⁻¹ * y) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [smul_eq_mul]
  congr 3
  have := Real.pi_pos.ne'
  push_cast
  field_simp

theorem plancherel (h : Bd f B) : Integrable (fun y => ‖wave f y‖ ^ 2) ∧ ∫ y, ‖wave f y‖ ^ 2 = 2 * Real.pi * ∫ σ, ‖f σ‖ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := (h.memLp 2).toLp f
  have hF : F =ᵐ[volume] f := (h.memLp 2).coeFn_toLp
  have h1 : ((𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
    refine (HalfStrip.FreeTail.Mul.fourier_integrable F (h.int.congr hF.symm)).trans (.of_forall fun ξ => ?_)
    simp only [Real.fourier_real_eq_integral_exp_smul]
    exact integral_congr_ae (hF.mono fun x hx => by simp only [hx])
  have ns : ∀ G : Lp ℂ 2 (volume : Measure ℝ), ‖G‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 := fun G => by
    have := L2.inner_def (𝕜 := ℂ) G G
    rw [inner_self_eq_norm_sq_to_K, integral_congr_ae (g := fun x => ((‖G x‖ ^ 2 : ℝ) : ℂ)) (.of_forall fun x => by simp only [inner_self_eq_norm_sq_to_K]; push_cast; rfl),
      integral_complex_ofReal] at this
    have t : ((‖G‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖G x‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow]; exact this
    exact Complex.ofReal_injective t
  have h2 : ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ σ, ‖f σ‖ ^ 2 := by
    calc _ = ∫ ξ, ‖(𝓕 F : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ ^ 2 := integral_congr_ae (h1.mono fun x hx => by simp only [hx])
      _ = ∫ σ, ‖F σ‖ ^ 2 := by rw [← ns, ← ns, Lp.norm_fourier_eq]
      _ = _ := integral_congr_ae (hF.mono fun x hx => by simp only [hx])
  have h3 : Integrable fun ξ => ‖𝓕 f ξ‖ ^ 2 := (Lp.memLp (𝓕 F : Lp ℂ 2 (volume : Measure ℝ))).norm.integrable_sq.congr (h1.mono fun x hx => by simp only [hx])
  have hp : -(2 * Real.pi)⁻¹ ≠ 0 := by have := Real.pi_pos; exact neg_ne_zero.2 (by positivity)
  simp only [wave_eq]
  refine ⟨h3.comp_mul_left' hp, ?_⟩
  rw [Measure.integral_comp_mul_left (fun x => ‖𝓕 f x‖ ^ 2), h2, inv_neg, inv_inv, abs_neg, abs_of_pos (by have := Real.pi_pos; positivity), smul_eq_mul]

theorem riemann (f : ℝ → ℂ) : Tendsto (wave f) (cocompact ℝ) (𝓝 0) := by
  have h1 := Real.zero_at_infty_fourier f
  have h2 : Tendsto (fun y : ℝ => -(2 * Real.pi)⁻¹ * y) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.mulLeft₀ (-(2 * Real.pi)⁻¹) (neg_ne_zero.2 (by have := Real.pi_pos; positivity))).isClosedEmbedding.tendsto_cocompact
  exact (h1.comp h2).congr fun y => (wave_eq f y).symm

theorem wave_le (f : ℝ → ℂ) (y : ℝ) : ‖wave f y‖ ≤ ∫ σ, ‖f σ‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (.of_forall fun σ => ?_)))
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Riemann-Lebesgue in two variables. -/
theorem riemann_two {k : ℝ × ℝ → ℝ} (hk : AEStronglyMeasurable k volume) (hle : ∀ p, |k p| ≤ B) (h0 : ∀ p, (B < |p.1| ∨ B < |p.2|) → k p = 0) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Y : ℝ => ∫ p : ℝ × ℝ, k p * Real.cos ((p.1 - p.2) * (a * Y))) atTop (𝓝 0) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hle 0)
  have hi : Integrable k := by
    have e : k = (Icc (-B) B ×ˢ Icc (-B) B).indicator k := by
      ext p
      by_cases hp : p ∈ Icc (-B) B ×ˢ Icc (-B) B
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp, h0 p]
        by_contra h
        push Not at h
        exact hp ⟨abs_le.1 h.1, abs_le.1 h.2⟩
    have hc : IsCompact (Icc (-B) B ×ˢ Icc (-B) B) := isCompact_Icc.prod isCompact_Icc
    rw [e]
    exact (integrable_indicator_iff hc.measurableSet).2 (Measure.integrableOn_of_bounded hc.measure_lt_top.ne hk (.of_forall hle))
  have hic : ∀ Y : ℝ, Integrable fun p : ℝ × ℝ => k p * Real.cos ((p.1 - p.2) * (a * Y)) := fun Y =>
    hi.mul_bdd (c := 1) (by fun_prop) (.of_forall fun p => by simpa using Real.abs_cos_le_one _)
  have hv : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := rfl
  have e1 : ∀ Y : ℝ, ∫ p : ℝ × ℝ, k p * Real.cos ((p.1 - p.2) * (a * Y)) = ∫ t, ∫ s, k (s, t) * Real.cos ((s - t) * (a * Y)) := fun Y => by
    rw [hv, integral_prod_symm _ (hv ▸ hic Y)]
  simp only [e1]
  rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
  have hs : ∀ᵐ t, Integrable fun s => k (s, t) := (hv ▸ hi).prod_left_ae
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ∫ s, ‖k (s, t)‖) (.of_forall fun Y => ?_) (.of_forall fun Y => ?_) (hv ▸ hi).norm.integral_prod_right ?_
  · exact (hv ▸ hic Y : Integrable _ ((volume : Measure ℝ).prod volume)).integral_prod_right.aestronglyMeasurable
  · filter_upwards [hs] with t ht
    refine norm_integral_le_of_norm_le ht.norm (.of_forall fun s => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Real.abs_cos_le_one _)
  · filter_upwards [hs] with t ht
    have h1 := (riemann fun s => (k (s, t) : ℂ)).comp ((tendsto_id.const_mul_atTop ha).mono_right atTop_le_cocompact)
    have h2 : Tendsto (fun Y : ℝ => ‖wave (fun s => (k (s, t) : ℂ)) (a * Y)‖) atTop (𝓝 0) := by simpa using h1.norm
    refine squeeze_zero_norm (fun Y => ?_) h2
    have e2 : ∫ s, k (s, t) * Real.cos ((s - t) * (a * Y)) = (Complex.exp ((-(t * (a * Y)) : ℝ) * Complex.I) * wave (fun s => (k (s, t) : ℂ)) (a * Y)).re := by
      rw [wave, ← integral_const_mul, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm]
      · refine integral_congr_ae (.of_forall fun s => ?_)
        simp only [Complex.reCLM_apply]
        conv_rhs => rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, mul_comm]
        congr 2; ring
      · refine (ht.ofReal.bdd_mul (c := 1) (f := fun s : ℝ => Complex.exp ((s * (a * Y) : ℝ) * Complex.I)) (by fun_prop) (.of_forall fun s => ?_)).const_mul _
        rw [Complex.norm_exp_ofReal_mul_I]
    rw [e2]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

end WaveTransform.Four
