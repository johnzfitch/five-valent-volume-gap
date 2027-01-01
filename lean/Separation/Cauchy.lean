/-
The forward half of "Completeness of Separation", regularity: the Cauchy transform solves `∂_w u = h` in the plane for a smooth function `h` with compact support.
-/
import Mathlib

namespace Separation.Cauchy

open MeasureTheory Set Filter Topology Complex

/-- The complex coordinate. -/
noncomputable def wc (p : ℝ × ℝ) : ℂ := p.1 + p.2 * I

/-- The derivative `∂_w = (∂_s - i ∂_t) / 2`. -/
noncomputable def pd (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := (fderiv ℝ u p (1, 0) - I * fderiv ℝ u p (0, 1)) / 2

/-- The Cauchy kernel `1 / (π w̄)`. -/
noncomputable def ker (p : ℝ × ℝ) : ℂ := (Real.pi * (starRingEnd ℂ) (wc p))⁻¹

lemma continuous_wc : Continuous wc := by unfold wc; fun_prop

lemma wc_sub (p q : ℝ × ℝ) : wc (p - q) = wc p - wc q := by unfold wc; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; ring

lemma normSq_wc (p : ℝ × ℝ) : normSq (wc p) = p.1 ^ 2 + p.2 ^ 2 := by unfold wc; rw [normSq_add_mul_I]

lemma wc_ne {p : ℝ × ℝ} (h : p ≠ 0) : wc p ≠ 0 := fun h0 => h (by
  have h1 := normSq_wc p
  rw [h0, map_zero] at h1
  exact Prod.ext (by simp only [Prod.fst_zero]; nlinarith [sq_nonneg p.1, sq_nonneg p.2]) (by simp only [Prod.snd_zero]; nlinarith [sq_nonneg p.1, sq_nonneg p.2]))

lemma norm_le_wc (p : ℝ × ℝ) : ‖p‖ ≤ ‖wc p‖ := by
  have h : ‖wc p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by rw [← normSq_eq_norm_sq, normSq_wc]
  refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs] <;> refine abs_le_of_sq_le_sq ?_ (norm_nonneg _) <;> rw [h] <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem ker_loc : LocallyIntegrable ker := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp) (ae_of_all _ fun p => ?_) ?_
  · by_cases hp : p = 0
    · subst hp; simp [ker, wc]
    unfold ker
    rw [norm_inv, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_mul, Real.rpow_neg_one]
    have h0 : 0 < ‖p‖ := norm_pos_iff.2 hp
    refine inv_anti₀ h0 ((norm_le_wc p).trans ?_)
    have := Real.pi_gt_three
    nlinarith [norm_nonneg (wc p)]
  · exact (Measurable.inv ((continuous_const.mul (continuous_conj.comp continuous_wc)).measurable)).aestronglyMeasurable

/-- The transform. -/
noncomputable def tr (h : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := ∫ z, h z * ker (p - z)

lemma tr_eq (h : ℝ × ℝ → ℂ) : tr h = convolution h ker (ContinuousLinearMap.mul ℝ ℂ) volume := rfl

variable {h : ℝ × ℝ → ℂ} (hs : ContDiff ℝ (⊤ : ℕ∞) h) (hc : HasCompactSupport h)
include hs hc

theorem tr_smooth : ContDiff ℝ (⊤ : ℕ∞) (tr h) := by
  rw [tr_eq]; exact hc.contDiff_convolution_left _ hs ker_loc

lemma fderiv_tr (p v : ℝ × ℝ) : fderiv ℝ (tr h) p v = ∫ z, fderiv ℝ h (p - z) v * ker z := by
  have h1 := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℂ) (μ := volume) (hs.of_le (by exact_mod_cast le_top)) ker_loc p
  rw [← tr_eq] at h1
  rw [h1.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply]
  · rfl
  · have h2 := (hc.fderiv ℝ).convolutionExists_left ((ContinuousLinearMap.mul ℝ ℂ).precompL (ℝ × ℝ)) (hs.continuous_fderiv (by simp)) ker_loc p
    exact h2.integrable_swap

omit hc in
lemma fd_cont (v : ℝ × ℝ) : Continuous fun p => fderiv ℝ h p v := (hs.continuous_fderiv (by simp)).clm_apply continuous_const

lemma fd_int (p v : ℝ × ℝ) : Integrable fun z => fderiv ℝ h (p - z) v * ker z := by
  have h2 : HasCompactSupport fun p => fderiv ℝ h p v := (hc.fderiv ℝ).comp_left (g := fun L : ℝ × ℝ →L[ℝ] ℂ => L v) (by simp)
  exact (h2.convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ) (fd_cont hs v) ker_loc p).integrable_swap

lemma pd_tr (p : ℝ × ℝ) : pd (tr h) p = ∫ z, pd h (p - z) * ker z := by
  unfold pd
  rw [fderiv_tr hs hc, fderiv_tr hs hc, ← integral_const_mul, ← integral_sub (fd_int hs hc p _) ((fd_int hs hc p _).const_mul I), ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; ring)

/-! ### Polar coordinates -/

omit hs hc in
/-- The point at the distance `r` in the direction `θ`, subtracted from `p`. -/
lemma shift_deriv (hs : ContDiff ℝ (⊤ : ℕ∞) h) (p : ℝ × ℝ) (r θ : ℝ) :
    HasDerivAt (fun r => h (p - (r * Real.cos θ, r * Real.sin θ))) (-(Real.cos θ * fderiv ℝ h (p - (r * Real.cos θ, r * Real.sin θ)) (1, 0) +
        Real.sin θ * fderiv ℝ h (p - (r * Real.cos θ, r * Real.sin θ)) (0, 1))) r ∧
      HasDerivAt (fun θ => h (p - (r * Real.cos θ, r * Real.sin θ))) (r * (Real.sin θ * fderiv ℝ h (p - (r * Real.cos θ, r * Real.sin θ)) (1, 0) -
        Real.cos θ * fderiv ℝ h (p - (r * Real.cos θ, r * Real.sin θ)) (0, 1))) θ := by
  have hd := (hs.differentiable (by simp)).differentiableAt (x := p - (r * Real.cos θ, r * Real.sin θ)) |>.hasFDerivAt
  have lin : ∀ (L : ℝ × ℝ →L[ℝ] ℂ) (x y : ℝ), L (x, y) = x * L (1, 0) + y * L (0, 1) := fun L x y => by
    rw [show ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) by simp, map_add, map_smul, map_smul]; simp
  constructor
  · have h1 : HasDerivAt (fun r : ℝ => p - (r * Real.cos θ, r * Real.sin θ)) (-(1 * Real.cos θ, 1 * Real.sin θ)) r :=
      (((hasDerivAt_id r).mul_const (Real.cos θ)).prodMk ((hasDerivAt_id r).mul_const (Real.sin θ))).const_sub p
    refine (hd.comp_hasDerivAt r h1).congr_deriv ?_
    rw [map_neg, lin]; push_cast; ring
  · have h1 : HasDerivAt (fun θ : ℝ => p - (r * Real.cos θ, r * Real.sin θ)) (-(r * -Real.sin θ, r * Real.cos θ)) θ :=
      (((Real.hasDerivAt_cos θ).const_mul r).prodMk ((Real.hasDerivAt_sin θ).const_mul r)).const_sub p
    refine (hd.comp_hasDerivAt θ h1).congr_deriv ?_
    rw [map_neg, lin]; push_cast; ring

/-- The point at the distance `r` in the direction `θ`, subtracted from `p`. -/
noncomputable def pq (p z : ℝ × ℝ) : ℝ × ℝ := p - (z.1 * Real.cos z.2, z.1 * Real.sin z.2)

/-- Minus the derivative in `r`. -/
noncomputable def dA (h : ℝ × ℝ → ℂ) (p z : ℝ × ℝ) : ℂ := Real.cos z.2 * fderiv ℝ h (pq p z) (1, 0) + Real.sin z.2 * fderiv ℝ h (pq p z) (0, 1)

/-- The derivative in `θ`, divided by `r`. -/
noncomputable def dB (h : ℝ × ℝ → ℂ) (p z : ℝ × ℝ) : ℂ := Real.sin z.2 * fderiv ℝ h (pq p z) (1, 0) - Real.cos z.2 * fderiv ℝ h (pq p z) (0, 1)

omit hs hc in
lemma pq_cont (p : ℝ × ℝ) : Continuous (pq p) := by unfold pq; fun_prop

omit hc in
lemma dAB_cont (p : ℝ × ℝ) : Continuous (dA h p) ∧ Continuous (dB h p) := by
  have hf1 := (fd_cont hs (1, 0)).comp (pq_cont p)
  have hf2 := (fd_cont hs (0, 1)).comp (pq_cont p)
  have c1 : Continuous fun z : ℝ × ℝ => ((Real.cos z.2 : ℝ) : ℂ) := by fun_prop
  have c2 : Continuous fun z : ℝ × ℝ => ((Real.sin z.2 : ℝ) : ℂ) := by fun_prop
  exact ⟨(c1.mul hf1).add (c2.mul hf2), (c2.mul hf1).sub (c1.mul hf2)⟩

omit hs hc in
lemma rect_int {f : ℝ × ℝ → ℂ} (hf : Continuous f) (R : ℝ) : IntegrableOn f (Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

omit hs hc in
lemma polar_eq (h : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ∀ z ∈ polarCoord.target, z.1 • (pd h (p - polarCoord.symm z) * ker (polarCoord.symm z)) = (dA h p z + I * dB h p z) / (2 * Real.pi) := fun z hz => by
  have hz0 : 0 < z.1 := hz.1
  have hz0' : (z.1 : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (starRingEnd ℂ) (wc (polarCoord.symm z)) = z.1 * (Real.cos z.2 - Real.sin z.2 * I) := by
    unfold wc
    simp only [polarCoord_symm_apply, map_add, map_mul, conj_ofReal, conj_I]; push_cast; ring
  have hu : ((Real.cos z.2 : ℂ) - Real.sin z.2 * I) * (Real.cos z.2 + Real.sin z.2 * I) = 1 := by
    have : ((Real.cos z.2 : ℂ)) ^ 2 + (Real.sin z.2 : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq z.2
    linear_combination this - (Real.sin z.2 : ℂ) ^ 2 * I_sq
  have h2 : ker (polarCoord.symm z) = (Real.cos z.2 + Real.sin z.2 * I) / (Real.pi * z.1) := by
    unfold ker
    rw [h1]
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    field_simp
    linear_combination hu
  rw [h2]
  change z.1 • (pd h (pq p z) * _) = _
  simp only [dA, dB, pd, real_smul]
  field_simp
  linear_combination (fderiv ℝ h (pq p z) (0, 1) * (-Real.sin z.2)) * I_sq

omit hc in
lemma int_dB (p : ℝ × ℝ) (R : ℝ) : ∫ z in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi, dB h p z = 0 := by
  have hpi := Real.pi_pos
  rw [Measure.volume_eq_prod, setIntegral_prod _ (rect_int (dAB_cont hs p).2 R)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
  have h1 : ∫ θ in (-Real.pi)..Real.pi, (r : ℂ) * dB h p (r, θ) = h (pq p (r, Real.pi)) - h (pq p (r, -Real.pi)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => (shift_deriv hs p r θ).2) ((continuous_const.mul ((dAB_cont hs p).2.comp (Continuous.prodMk_right r))).intervalIntegrable _ _)
  have h2 : pq p (r, Real.pi) = pq p (r, -Real.pi) := by unfold pq; dsimp only; rw [Real.cos_neg, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [h2, sub_self, intervalIntegral.integral_const_mul] at h1
  have h3 := (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hr.1.ne')
  rwa [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo] at h3

omit hc in
lemma int_dA (p : ℝ × ℝ) {R : ℝ} (hR0 : 0 < R) (hfar : ∀ θ, pq p (R, θ) ∉ tsupport h) : ∫ z in Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi, dA h p z = 2 * Real.pi * h p := by
  have hpi := Real.pi_pos
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact rect_int (dAB_cont hs p).1 R)]
  have h1 : ∀ θ ∈ Ioo (-Real.pi) Real.pi, ∫ r in Ioo 0 R, dA h p (r, θ) = h p := fun θ _ => by
    have h2 : ∫ r in (0 : ℝ)..R, -dA h p (r, θ) = h (pq p (R, θ)) - h (pq p (0, θ)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => (shift_deriv hs p r θ).1) (((dAB_cont hs p).1.comp (Continuous.prodMk_left θ)).neg.intervalIntegrable _ _)
    have h3 : h (pq p (R, θ)) = 0 := image_eq_zero_of_notMem_tsupport (hfar θ)
    have h4 : pq p (0, θ) = p := by simp [pq]
    rw [h3, h4, intervalIntegral.integral_neg, zero_sub, neg_inj, intervalIntegral.integral_of_le hR0.le, integral_Ioc_eq_integral_Ioo] at h2
    exact h2
  rw [setIntegral_congr_fun measurableSet_Ioo h1, setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), real_smul]
  push_cast; ring

/-- **The transform solves the equation.** -/
theorem pd_tr_eq (p : ℝ × ℝ) : pd (tr h) p = h p := by
  rw [pd_tr hs hc, ← integral_comp_polarCoord_symm]
  obtain ⟨R₀, hR₀⟩ := (hc.isCompact.isBounded).exists_norm_le
  set R := 2 * (max 0 R₀ + ‖p‖) + 1 with hR
  have hR0 : 0 < R := by have := le_max_left 0 R₀; positivity
  -- far away the function vanishes with its derivatives
  have hfar : ∀ r θ, R ≤ r → p - (r * Real.cos θ, r * Real.sin θ) ∉ tsupport h := fun r θ hr hmem => by
    have h1 := hR₀ _ hmem
    have hp1 := norm_fst_le p; have hp2 := norm_snd_le p
    have h2 := (norm_fst_le _).trans h1
    have h3 := (norm_snd_le _).trans h1
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at h2 h3 hp1 hp2
    have h4 := le_max_right 0 R₀
    have hr0 : 0 < r := hR0.trans_le hr
    have k1 : |r * Real.cos θ| ≤ max 0 R₀ + ‖p‖ := by rw [abs_le] at *; constructor <;> linarith [h2.1, h2.2, hp1.1, hp1.2]
    have k2 : |r * Real.sin θ| ≤ max 0 R₀ + ‖p‖ := by rw [abs_le] at *; constructor <;> linarith [h3.1, h3.2, hp2.1, hp2.2]
    have h5 : r ^ 2 = (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by have := Real.cos_sq_add_sin_sq θ; linear_combination -r ^ 2 * this
    have k3 : (r * Real.cos θ) ^ 2 ≤ (max 0 R₀ + ‖p‖) ^ 2 := by rw [← sq_abs]; gcongr
    have k4 : (r * Real.sin θ) ^ 2 ≤ (max 0 R₀ + ‖p‖) ^ 2 := by rw [← sq_abs]; gcongr
    have := le_max_left 0 R₀
    nlinarith [norm_nonneg p]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet (polar_eq h p), integral_div]
  -- the finite rectangle
  have hzero : ∀ z : ℝ × ℝ, R ≤ z.1 → dA h p z = 0 ∧ dB h p z = 0 := fun z hz => by
    have h1 : fderiv ℝ h (pq p z) = 0 := by
      by_contra hne
      exact hfar z.1 z.2 hz (support_fderiv_subset ℝ hne)
    simp [dA, dB, h1]
  have hsub : Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]; exact prod_mono (fun x hx => hx.1) subset_rfl
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet hsub fun z hz => ?_]
  swap
  · rw [polarCoord_target] at hz
    have h1 : R ≤ z.1 := by
      by_contra hlt
      exact hz.2 ⟨⟨hz.1.1, not_le.1 hlt⟩, hz.1.2⟩
    rw [(hzero z h1).1, (hzero z h1).2]; simp
  rw [integral_add (rect_int (dAB_cont hs p).1 R) ((rect_int (dAB_cont hs p).2 R).const_mul I), integral_const_mul]
  have hpi := Real.pi_pos
  rw [int_dA hs p hR0 (fun θ => hfar R θ le_rfl), int_dB hs p R]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp; ring

end Separation.Cauchy
