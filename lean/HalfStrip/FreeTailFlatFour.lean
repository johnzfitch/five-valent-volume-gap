/-
Tools for the Fourier transform on `L²(ℝ)`: it agrees with the Fourier integral on `L¹ ∩ L²`; the damped functions `e^{-εU} h` converge in `L²`;
the branch of the square root in `zeta`.
-/
import HalfStrip.FreeTailFlatLaplace

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology FourierTransform SchwartzMap
open scoped Interval ENNReal ContDiff

/-- The space `L²(ℝ; ℂ)`. -/
noncomputable abbrev L2 := Lp ℂ 2 (volume : Measure ℝ)

/-- On `L¹ ∩ L²` the Fourier transform is given by the integral. -/
theorem fourier_ae_eq (G : L2) (hG : Integrable (G : ℝ → ℂ)) : ((𝓕 G : L2) : ℝ → ℂ) =ᵐ[volume] 𝓕 (G : ℝ → ℂ) := by
  have hc : Continuous (𝓕 (G : ℝ → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hG
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable fun φ hφ hs => ?_
  have hs' : HasCompactSupport (fun x => (φ x : ℂ)) := hs.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  let Φ : 𝓢(ℝ, ℂ) := hs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ)
  have h1 := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq G) Φ
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply] at h1
  have h2 := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner Φ.integrable hG
  have h3 : ∀ x, φ x • (𝓕 G : L2) x = Φ x • (𝓕 G : L2) x := fun x => Complex.real_smul (z := (𝓕 G : L2) x)
  have h4 : ∀ x, φ x • 𝓕 (G : ℝ → ℂ) x = Φ x • 𝓕 (G : ℝ → ℂ) x := fun x => Complex.real_smul (z := 𝓕 (G : ℝ → ℂ) x)
  simp_rw [h3, h4]
  rw [← h1]
  simpa using! h2

/-- The damped function. -/
noncomputable def damp (ε : ℝ) (h : ℝ → ℝ) (U : ℝ) : ℂ := (Real.exp (-ε * U) * h U : ℝ)

theorem norm_damp_le {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) {h : ℝ → ℝ} (h0 : ∀ U ≤ a, h U = 0) (U : ℝ) : ‖damp ε h U‖ ≤ ‖h U‖ := by
  rw [damp, Complex.norm_real, norm_mul]
  rcases le_or_gt U a with hU | hU
  · simp [h0 U hU]
  · refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
    nlinarith

theorem aesm_damp {ε : ℝ} {h : ℝ → ℝ} (hm : Measurable h) : AEStronglyMeasurable (damp ε h) volume := by
  unfold damp
  exact (by fun_prop : Measurable _).aestronglyMeasurable

theorem memLp_damp {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) {h : ℝ → ℝ} (hm : Measurable h) (h0 : ∀ U ≤ a, h U = 0) (h2 : MemLp h 2) :
    MemLp (damp ε h) 2 :=
  h2.mono (aesm_damp hm) (Eventually.of_forall (norm_damp_le ha hε h0))

theorem integrable_damp {a ε : ℝ} (hε : 0 < ε) {h : ℝ → ℝ} (h0 : ∀ U ≤ a, h U = 0) (h2 : MemLp h 2) : Integrable (damp ε h) := by
  have h1 : MemLp (fun U => Real.exp (-ε * U)) 2 (volume.restrict (Ioi a)) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop : Continuous _).aestronglyMeasurable]
    refine (integrableOn_exp_mul_Ioi (a := -(2 * ε)) (by linarith) a).congr (Eventually.of_forall fun U => ?_)
    simp only
    rw [sq, ← Real.exp_add]
    ring_nf
  have h3 : IntegrableOn (fun U => Real.exp (-ε * U) * h U) (Ioi a) := h1.integrable_mul (h2.restrict _)
  have h4 : Integrable (fun U => Real.exp (-ε * U) * h U) := by
    refine (integrableOn_iff_integrable_of_support_subset fun U hU => ?_).1 h3
    by_contra hc
    exact hU (by simp [h0 U (not_lt.1 hc)])
  exact h4.ofReal

theorem damp_zero (h : ℝ → ℝ) : damp 0 h = fun U => (h U : ℂ) := by
  funext U
  simp [damp]

/-- The damped functions converge in `L²`. -/
theorem tendsto_damp {a : ℝ} (ha : 0 ≤ a) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hl : Tendsto ε atTop (𝓝 0)) {h : ℝ → ℝ} (hm : Measurable h)
    (h0 : ∀ U ≤ a, h U = 0) (h2 : MemLp h 2) :
    Tendsto (fun n => (memLp_damp ha (hε n) hm h0 h2).toLp (damp (ε n) h)) atTop (𝓝 ((memLp_damp ha le_rfl hm h0 h2).toLp (damp 0 h))) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have key : Tendsto (fun n => ∫⁻ U, ‖(damp (ε n) h - damp 0 h) U‖ₑ ^ (2 : ℝ)) atTop (𝓝 (∫⁻ _ : ℝ, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun U => ‖2 * h U‖ₑ ^ (2 : ℝ)) (fun n => ?_) (fun n => Eventually.of_forall fun U => ?_) ?_
      (Eventually.of_forall fun U => ?_)
    · exact ((aesm_damp hm).sub (aesm_damp hm)).enorm.pow_const _
    · refine ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.2 ?_) (by norm_num)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Real.norm_two, two_mul]
      exact add_le_add (norm_damp_le ha (hε n) h0 U) (norm_damp_le ha le_rfl h0 U)
    · have := (h2.const_mul 2).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (h2.const_mul 2).aestronglyMeasurable] at this
      simp only [ENNReal.toReal_ofNat] at this
      exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 this).ne
    · have : Tendsto (fun n => damp (ε n) h U) atTop (𝓝 (damp 0 h U)) := by
        have hc : Continuous fun e : ℝ => damp e h U := by unfold damp; fun_prop
        exact (hc.tendsto 0).comp hl
      have h3 := ((this.sub_const (damp 0 h U)).enorm).ennrpow_const (2 : ℝ)
      simpa using h3
  rw [lintegral_zero] at key
  have h4 := key.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h4
  refine h4.congr fun n => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) ((aesm_damp hm).sub (aesm_damp hm))]
  simp

/-! ### The square root -/

theorem zeta_re (w ξ : ℝ) : 0 ≤ (zeta w ξ).re := by
  rw [zeta]
  split_ifs
  · simp [Real.sqrt_nonneg]
  · simp

theorem zeta_im (w ξ : ℝ) : 0 ≤ ξ * (zeta w ξ).im := by
  rw [zeta]
  split_ifs
  · simp
  · simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    have : 0 ≤ ξ * (SignType.sign ξ : ℝ) := by rw [self_mul_sign]; exact abs_nonneg _
    have h2 := mul_nonneg this (Real.sqrt_nonneg ((4 * Real.pi * ξ) ^ 2 - w ^ 2))
    linarith

theorem zeta_sq {w ξ : ℝ} (hw : 0 ≤ w) (hξ : ξ ≠ 0) : zeta w ξ ^ 2 = (w : ℂ) ^ 2 - ((4 * Real.pi * ξ : ℝ) : ℂ) ^ 2 := by
  rw [zeta]
  split_ifs with h
  · have h1 : (4 * Real.pi * ξ) ^ 2 ≤ w ^ 2 := by rw [← sq_abs (4 * Real.pi * ξ)]; gcongr
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  · have h1 : w ^ 2 ≤ (4 * Real.pi * ξ) ^ 2 := by rw [← sq_abs (4 * Real.pi * ξ)]; gcongr; exact (not_le.1 h).le
    have h2 : ((SignType.sign ξ : ℝ)) ^ 2 = 1 := by
      rcases lt_or_gt_of_ne hξ with h | h
      · simp [sign_neg h]
      · simp [sign_pos h]
    rw [mul_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, h2, Real.sq_sqrt (by linarith)]
    push_cast
    ring

/-- A root in the right quadrant is close to `zeta`. -/
theorem norm_sub_zeta_le {w ξ : ℝ} (hξ : ξ ≠ 0) {z : ℂ} (h1 : 0 ≤ z.re) (h2 : 0 ≤ ξ * z.im) :
    ‖z - zeta w ξ‖ * ‖zeta w ξ‖ ≤ ‖z ^ 2 - zeta w ξ ^ 2‖ := by
  rw [show z ^ 2 - zeta w ξ ^ 2 = (z - zeta w ξ) * (z + zeta w ξ) by ring, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  have h3 := mul_nonneg h1 (zeta_re w ξ)
  have h4 : 0 ≤ z.im * (zeta w ξ).im := by
    have := mul_nonneg h2 (zeta_im w ξ)
    have h5 : 0 < ξ ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ξ ^ 2 * (z.im * (zeta w ξ).im)) h5
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]

theorem delta_add_zeta_ne {δ : ℝ} (hδ : 0 < δ) (w ξ : ℝ) : (δ : ℂ) + zeta w ξ ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
  linarith [zeta_re w ξ]

end HalfStrip.FreeTail.Flat
