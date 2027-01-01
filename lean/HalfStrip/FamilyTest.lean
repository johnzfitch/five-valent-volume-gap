/-
Test functions of the half-step family ("The Spectrum on the Half-Strip", `strip.tex`, Section 1): a `C²` function with bounded support and
the two zero traces is in the domain of the strip operator, also if it does not vanish near the corner.
-/
import HalfStrip.LocalCut
import HalfStrip.LocalPot
import HalfStrip.OperatorTest

namespace HalfStrip

open MeasureTheory Set Filter Topology Corner

/-- The mixed derivative as in `stripL`. -/
noncomputable def mixed (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => deriv (fun t => F (s, t)) p.2) p.1

theorem hasDerivAt_snd {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (s t : ℝ) : HasDerivAt (fun t => F (s, t)) (fderiv ℝ F (s, t) (0, 1)) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) (0, 1) t := (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  exact (hF.differentiable (by norm_num) (s, t)).hasFDerivAt.comp_hasDerivAt t h1

theorem contDiff_dt {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 fun p => fderiv ℝ F p (0, 1) :=
  (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem hasDerivAt_fst {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (s t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ F (s, t) (0, 1)) (mixed F (s, t)) s := by
  have h1 : HasDerivAt (fun s : ℝ => ((s, t) : ℝ × ℝ)) (1, 0) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have h2 := ((contDiff_dt hF).differentiable (by norm_num) (s, t)).hasFDerivAt.comp_hasDerivAt s h1
  have h3 : (fun s => deriv (fun t => F (s, t)) t) = fun s => fderiv ℝ F (s, t) (0, 1) := funext fun s => (hasDerivAt_snd hF s t).deriv
  have h4 : mixed F (s, t) = deriv (fun s => fderiv ℝ F (s, t) (0, 1)) s := by unfold mixed; dsimp only; rw [h3]
  rw [h4]
  exact h2.differentiableAt.hasDerivAt

theorem mixed_eq {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (p : ℝ × ℝ) : mixed F p = fderiv ℝ (fun p => fderiv ℝ F p (0, 1)) p (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => ((s, p.2) : ℝ × ℝ)) (1, 0) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h2 := ((contDiff_dt hF).differentiable (by norm_num) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.1 h1
  exact (hasDerivAt_fst hF p.1 p.2).unique h2

theorem mixed_continuous {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) : Continuous (mixed F) := by
  rw [show mixed F = _ from funext (mixed_eq hF)]
  exact ((contDiff_dt hF).continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- A `C²` function with zero values on the axes is the double primitive of its mixed derivative. -/
theorem dprim_mixed {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h1 : ∀ x ∈ Icc 0 t, F (0, x) = 0)
    (h2 : F (s, 0) = 0) : F (s, t) = ∫ p in Ioc 0 s ×ˢ Ioc 0 t, mixed F p := by
  have hc := mixed_continuous hF
  have hi : IntegrableOn (mixed F) (Ioc 0 s ×ˢ Ioc 0 t) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hcg : ∀ x, Continuous fun y => fderiv ℝ F (x, y) (0, 1) := fun x => (contDiff_dt hF).continuous.comp (continuous_const.prodMk continuous_id)
  have e1 : ∀ y, ∫ x in Ioc 0 s, mixed F (x, y) = fderiv ℝ F (s, y) (0, 1) - fderiv ℝ F (0, y) (0, 1) := fun y => by
    rw [← intervalIntegral.integral_of_le hs]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_fst hF x y)
      ((hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  have e2 : ∀ x, ∫ y in Ioc 0 t, fderiv ℝ F (x, y) (0, 1) = F (x, t) - F (x, 0) := fun x => by
    rw [← intervalIntegral.integral_of_le ht]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_snd hF x y) ((hcg x).intervalIntegrable _ _)
  have hi' : Integrable (mixed F) ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 t))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi']
  simp only [e1]
  have hii : ∀ x, IntegrableOn (fun y => fderiv ℝ F (x, y) (0, 1)) (Ioc 0 t) := fun x =>
    ((hcg x).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [integral_sub (hii s) (hii 0), e2, e2, h2, h1 t (right_mem_Icc.2 ht), h1 0 (left_mem_Icc.2 ht)]
  ring

/-- The bound `|F| ≤ M s t`. -/
theorem abs_le_mul {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (h1 : ∀ t ∈ Icc 0 Real.pi, F (0, t) = 0) (h2 : ∀ s, 0 ≤ s → F (s, 0) = 0) (S : ℝ) :
    ∃ M, 0 ≤ M ∧ (∀ p ∈ Icc 0 S ×ˢ Icc 0 Real.pi, |mixed F p| ≤ M) ∧ ∀ p ∈ Icc 0 S ×ˢ Icc 0 Real.pi, |F p| ≤ M * (p.1 * p.2) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc 0 S ×ˢ Icc 0 Real.pi) (mixed_continuous hF).continuousOn
  refine ⟨|M|, abs_nonneg _, fun p hp => (hM p hp).trans (le_abs_self M), fun p hp => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
  rw [show F p = F (p.1, p.2) from rfl, dprim_mixed hF a1 a3 (fun x hx => h1 x ⟨hx.1, hx.2.trans a4⟩) (h2 _ a1), ← Real.norm_eq_abs]
  have hv : volume.real (Ioc 0 p.1 ×ˢ Ioc 0 p.2) = p.1 * p.2 := by
    rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le a1, Real.volume_real_Ioc_of_le a3, sub_zero, sub_zero]
  rw [← hv]
  refine norm_setIntegral_le_of_norm_le_const (volume_box_lt_top _ _) fun q hq => (hM q ?_).trans (le_abs_self M)
  exact ⟨⟨hq.1.1.le, hq.1.2.trans a2⟩, hq.2.1.le, hq.2.2.trans a4⟩

/-- A `C²` function with bounded support and zero values at `s = 0` and at `t = 0` is in the domain, with the image `ℒ F`. -/
theorem inDomain_of_contDiff {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hs : ∃ s₀, ∀ p ∈ closedStrip, s₀ ≤ p.1 → F p = 0)
    (h1 : ∀ t ∈ Icc 0 Real.pi, F (0, t) = 0) (h2 : ∀ s, 0 ≤ s → F (s, 0) = 0) (lam c : ℝ) :
    ∃ q : H × H, InDomain 0 (1 / 2) lam c False q ∧ q.1 =ᵐ[volume.restrict strip] F ∧
      q.2 =ᵐ[volume.restrict strip] stripL 0 (1 / 2) lam c F := by
  obtain ⟨s₀, hs⟩ := hs
  set S := max s₀ 1 with hSdef
  have hS : 0 < S := one_pos.trans_le (le_max_right _ _)
  have hpi := Real.pi_pos
  obtain ⟨M, hM, hmix, hFM⟩ := abs_le_mul hF h1 h2 S
  obtain ⟨C, hC, hV⟩ := potential_half_bound lam c S
  have hsub : box S Real.pi ⊆ Icc 0 S ×ˢ Icc 0 Real.pi := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hmem : ∀ p ∈ strip, p.1 ≤ S → p ∈ box S Real.pi := fun p hp h => ⟨⟨hp.1, h⟩, hp.2.1, hp.2.2.le⟩
  -- the product with the potential is bounded
  have hVF : ∀ p ∈ box S Real.pi, |potential 0 (1 / 2) lam c p * F p| ≤ 2 * (C * (M * (S * Real.pi)) + M) := fun p hp => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := id hp
    have b1 := hV p hp
    have b2 := hFM p (hsub hp)
    have b3 : |cw p| * (p.1 * p.2) ≤ 1 := by
      have e : cw p = p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2 := rfl
      have d1 : 0 < p.1 ^ 2 + p.2 ^ 2 := by positivity
      rw [e, abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith [sq_nonneg (p.1 - p.2), mul_pos a1 a3]
    have b4 : p.1 * p.2 ≤ S * Real.pi := mul_le_mul a2 a4 a3.le hS.le
    have b5 : |potential 0 (1 / 2) lam c p| ≤ 2 * (C + |cw p|) := by
      have := abs_add_le (potential 0 (1 / 2) lam c p / 2 - cw p) (cw p)
      rw [sub_add_cancel, abs_div, abs_two] at this
      linarith
    have b6 : 0 ≤ p.1 * p.2 := (mul_pos a1 a3).le
    rw [abs_mul]
    calc _ ≤ 2 * (C + |cw p|) * (M * (p.1 * p.2)) := mul_le_mul b5 b2 (abs_nonneg _) (by positivity)
      _ = 2 * (C * (M * (p.1 * p.2)) + M * (|cw p| * (p.1 * p.2))) := by ring
      _ ≤ 2 * (C * (M * (S * Real.pi)) + M * 1) := by gcongr
      _ = _ := by ring
  -- both functions vanish for large `s`
  have hF0 : ∀ p ∈ strip, S < p.1 → F p = 0 := fun p hp h => by
    have hp' : p ∈ closedStrip := ⟨mem_Ici.2 (le_of_lt (mem_Ioi.1 hp.1)), hp.2.1.le, hp.2.2.le⟩
    exact hs p hp' ((le_max_left _ _).trans h.le)
  have hG0 : ∀ p ∈ strip, S < p.1 → mixed F p = 0 := fun p hp h => by
    have h3 : (fun s => deriv (fun t => F (s, t)) p.2) =ᶠ[𝓝 p.1] fun _ => 0 := by
      filter_upwards [lt_mem_nhds h] with s hs'
      have h4 : (fun t => F (s, t)) =ᶠ[𝓝 p.2] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hp.2.1 hp.2.2] with t ht
        exact hF0 (s, t) ⟨hS.trans hs', ht⟩ hs'
      rw [h4.deriv_eq, deriv_const]
    unfold mixed
    rw [h3.deriv_eq, deriv_const]
  have hL0 : ∀ p ∈ strip, S < p.1 → stripL 0 (1 / 2) lam c F p = 0 := fun p hp h => by
    change 2 * mixed F p + _ = 0
    rw [hG0 p hp h, hF0 p hp h, mul_zero, mul_zero, add_zero]
  have hmeas : MeasurableSet strip := measurableSet_strip
  have hfin : ∀ f : ℝ × ℝ → ℝ, AEStronglyMeasurable f (volume.restrict strip) → (∀ p ∈ strip, S < p.1 → f p = 0) →
      (∃ B, ∀ p ∈ box S Real.pi, |f p| ≤ B) → MemLp f 2 (volume.restrict strip) := by
    rintro f hf h0 ⟨B, hB⟩
    have hB' : MemLp ((box S Real.pi).indicator fun _ => |B|) 2 (volume.restrict strip) :=
      memLp_indicator_const 2 (measurableSet_box _ _).nullMeasurableSet _ (.inr ((Measure.restrict_apply_le _ _).trans_lt (volume_box_lt_top _ _)).ne)
    refine hB'.mono hf ?_
    filter_upwards [ae_restrict_mem hmeas] with p hp
    rcases le_or_gt p.1 S with h | h
    · rw [indicator_of_mem (hmem p hp h), Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      exact (hB p (hmem p hp h)).trans (le_abs_self B)
    · rw [h0 p hp h, norm_zero]; exact norm_nonneg _
  have hVm : ContinuousOn (potential 0 (1 / 2) lam c) strip := fun p hp => (Op.potential_continuousAt _ _ _ _ hp).continuousWithinAt
  have m1 : MemLp F 2 (volume.restrict strip) := hfin F hF.continuous.aestronglyMeasurable hF0
    ⟨M * (S * Real.pi), fun p hp => (hFM p (hsub hp)).trans (by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := id hp
      gcongr)⟩
  have m2 : MemLp (stripL 0 (1 / 2) lam c F) 2 (volume.restrict strip) := by
    refine hfin _ ?_ hL0 ⟨2 * M + 2 * (C * (M * (S * Real.pi)) + M), fun p hp => ?_⟩
    · exact (((mixed_continuous hF).continuousOn.const_smul (2 : ℝ)).add (hVm.mul hF.continuous.continuousOn)).aestronglyMeasurable hmeas
    · refine (abs_add_le _ _).trans (add_le_add ?_ (hVF p hp))
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hmix p (hsub hp)) two_pos.le
  refine ⟨(m1.toLp _, m2.toLp _), ⟨F, hF.continuous.continuousOn, m1.coeFn_toLp, h1, h2, fun h => h.elim, ?_, fun s t hs' ht => ?_⟩,
    m1.coeFn_toLp, m2.coeFn_toLp⟩
  · have hd : ∀ (p : ℝ × ℝ) (b : ℝ), p.1 ≤ dist p (0, b) := fun p b => by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero]
      exact (le_abs_self _).trans (le_max_left _ _)
    have key : ∀ p ∈ closedStrip, ∀ b, dist p (0, b) ≤ 1 → |F p| ≤ M * Real.pi * dist p (0, b) ^ (1 : ℝ) := fun p hp b h => by
      have hp1 : 0 ≤ p.1 := hp.1
      refine (hFM p ⟨⟨hp1, ((hd p b).trans h).trans (le_max_right _ _)⟩, hp.2⟩).trans ?_
      rw [Real.rpow_one, mul_assoc, mul_comm Real.pi]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hd p b) hp.2.2 hp.2.1 dist_nonneg) hM
    exact ⟨1, one_pos, M * Real.pi, fun p hp => ⟨key p hp 0, key p hp Real.pi⟩⟩
  · have hle := (Measure.restrict_mono (μ := volume) (box_mono (le_refl s) ht.2) le_rfl).trans (restrict_box_le s)
    have hae : ∀ᵐ p ∂volume.restrict (Ioc 0 s ×ˢ Ioc 0 t), 2 * mixed F p =
        m2.toLp _ p - potential 0 (1 / 2) lam c p * F p := by
      filter_upwards [ae_mono hle m2.coeFn_toLp] with p hp
      rw [hp]; change _ = 2 * mixed F p + _ - _; ring
    have hi : IntegrableOn (fun p => 2 * mixed F p) (Ioc 0 s ×ˢ Ioc 0 t) :=
      (((mixed_continuous hF).const_smul (2 : ℝ)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    refine ⟨hi.congr hae, ?_⟩
    rw [← integral_congr_ae hae, integral_const_mul, ← dprim_mixed hF hs' ht.1 (fun x hx => h1 x ⟨hx.1, hx.2.trans ht.2⟩) (h2 s hs')]
    ring

end HalfStrip
