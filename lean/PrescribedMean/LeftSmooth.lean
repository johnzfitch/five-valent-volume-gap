/-
The left end, part 44: a smooth function near the corner is a solution.
-/
import PrescribedMean.LeftTrial

namespace PrescribedMean.LeftSmooth

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Corner LeftDom LeftSol LeftFlip LeftTrial
open scoped ENNReal ContDiff

variable {F : ℝ × ℝ → ℝ}

/-- The derivative in the first variable. -/
noncomputable def Fs (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (1, 0)

/-- The mixed derivative. -/
noncomputable def Fm (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ (Fs F) p (0, 1)

theorem fs_smooth (h : ContDiff ℝ 2 F) : ContDiff ℝ 1 (Fs F) := (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem fm_cont (h : ContDiff ℝ 2 F) : Continuous (Fm F) := ((fs_smooth h).continuous_fderiv (by simp)).clm_apply continuous_const

theorem deriv_fst {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : DifferentiableAt ℝ f p) : HasDerivAt (fun x => f (x, p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
  h.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, p.2)) p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

theorem deriv_snd {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : DifferentiableAt ℝ f p) : HasDerivAt (fun x => f (p.1, x)) (fderiv ℝ f p (0, 1)) p.2 :=
  h.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (p.1, x)) p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

theorem fs_deriv (h : ContDiff ℝ 2 F) (s t : ℝ) : HasDerivAt (fun x => F (x, t)) (Fs F (s, t)) s :=
  deriv_fst (p := (s, t)) (h.differentiable (by norm_num) _)

theorem fm_deriv (h : ContDiff ℝ 2 F) (s t : ℝ) : HasDerivAt (fun x => Fs F (s, x)) (Fm F (s, t)) t :=
  deriv_snd (p := (s, t)) ((fs_smooth h).differentiable (by norm_num) _)

theorem fs_zero (h : ContDiff ℝ 2 F) (h0 : ∀ s, F (s, 0) = 0) (s : ℝ) : Fs F (s, 0) = 0 := by
  have h1 := fs_deriv h s 0
  simp only [h0] at h1
  exact h1.unique (hasDerivAt_const s 0)

theorem dprim_eq (h : ContDiff ℝ 2 F) (h0 : ∀ s, F (s, 0) = 0) (h1 : ∀ t, F (0, t) = 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dprim (Fm F) (s, t) = F (s, t) := by
  have hc := fm_cont h
  have hc1 := (fs_smooth h).continuous
  have hi : IntegrableOn (Fm F) (Ioc 0 s ×ˢ Ioc 0 t) := (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have e1 : ∀ x : ℝ, ∫ y in Ioc 0 t, Fm F (x, y) = Fs F (x, t) := fun x => by
    rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => fm_deriv h x y) ((hc.comp (by fun_prop)).intervalIntegrable _ _),
      fs_zero h h0, sub_zero]
  rw [dprim, box, Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  simp only [e1]
  rw [← intervalIntegral.integral_of_le hs, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => fs_deriv h x t) ((hc1.comp (by fun_prop)).intervalIntegrable _ _), h1, sub_zero]

theorem fs_ev {p : ℝ × ℝ} {f : ℝ × ℝ → ℝ} (h : F =ᶠ[𝓝 p] f) : Fs F =ᶠ[𝓝 p] Fs f := by
  filter_upwards [h.eventuallyEq_nhds] with q hq
  rw [Fs, Fs, hq.fderiv_eq]

theorem fm_ev {p : ℝ × ℝ} {f : ℝ × ℝ → ℝ} (h : F =ᶠ[𝓝 p] f) : Fm F p = Fm f p := by rw [Fm, Fm, (fs_ev h).fderiv_eq]

theorem fm_const (p : ℝ × ℝ) : Fm (fun _ => (0 : ℝ)) p = 0 := by
  have : Fs (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by funext q; simp [Fs]
  rw [Fm, this]; simp

/-- The image of a smooth function. -/
noncomputable def img (m n : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 2 * Fm F p + V m n p * F p

theorem img_zero (m n : ℕ) (hz : ∀ p : ℝ × ℝ, 1 ≤ p.1 ∨ 1 ≤ p.2 → F p = 0) {p : ℝ × ℝ} (hp : 1 < p.1 ∨ 1 < p.2) : img m n F p = 0 := by
  have h1 : F =ᶠ[𝓝 p] fun _ => 0 := by
    rcases hp with h | h
    · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with q hq using hz q (Or.inl (le_of_lt hq))
    · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with q hq using hz q (Or.inr (le_of_lt hq))
  rw [img, fm_ev h1, fm_const, h1.eq_of_nhds]; simp

theorem sol_smooth (m n : ℕ) (h : ContDiff ℝ 2 F) (h0 : ∀ s, F (s, 0) = 0) (h1 : ∀ t, F (0, t) = 0) (hz : ∀ p : ℝ × ℝ, 1 ≤ p.1 ∨ 1 ≤ p.2 → F p = 0)
    {ε : ℝ} (hε : 0 < ε) (he : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 < ε → F p = 0) : Sol m (2 * n) F (img m n F) := by
  have hpi := Real.pi_gt_three
  have hc := fm_cont h
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hKb⟩ := hK.exists_bound_of_continuousOn (h.continuous_fderiv (by norm_num)).continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hKb (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by linarith⟩⟩)
  have lip : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi, |F p - F q| ≤ K * ‖p - q‖ := fun p hp q hq =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => h.differentiable (by norm_num) x) hKb ((convex_Icc _ _).prod (convex_Icc _ _)) hq hp
  have b1 : ∀ p ∈ closedStrip, |F p| ≤ K * p.1 := fun p hp => by
    rcases le_total 1 p.1 with h2 | h2
    · rw [hz p (Or.inl h2), abs_zero]; exact mul_nonneg hK0 hp.1
    · have := lip p ⟨⟨hp.1, h2⟩, hp.2⟩ (0, p.2) ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩
      rwa [h1, sub_zero, show p - (0, p.2) = (p.1, 0) by ext <;> simp, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ p.1 from hp.1)] at this
  have b3 : ∀ s, 0 ≤ s → ∀ t ∈ Icc 0 Real.pi, ∀ t' ∈ Icc 0 Real.pi, |F (s, t) - F (s, t')| ≤ K * |t - t'| := fun s hs t ht t' ht' => by
    rcases le_total 1 s with h2 | h2
    · rw [hz (s, t) (Or.inl h2), hz (s, t') (Or.inl h2), sub_zero, abs_zero]; positivity
    · have := lip (s, t) ⟨⟨hs, h2⟩, ht⟩ (s, t') ⟨⟨hs, h2⟩, ht'⟩
      rwa [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs] at this
  have b2 : ∀ p ∈ closedStrip, |F p| ≤ K * p.2 := fun p hp => by
    have := b3 p.1 hp.1 p.2 hp.2 0 ⟨le_rfl, by linarith⟩
    rwa [h0, sub_zero, sub_zero, abs_of_nonneg hp.2.1] at this
  have hmix : mix m n F (img m n F) = Fm F := by funext p; simp only [mix, img]; ring
  have zp : ∀ s, F (s, Real.pi) = 0 := fun s => hz _ (Or.inr (by simp only; linarith))
  refine ⟨?_, 4 * K ^ 2, fun S hS => ⟨by positivity, fun s _ => h0 s, fun s hs t ht t' ht' => ?_, fun p hp => ?_, fun _ p hp => ?_⟩⟩
  · rw [hf2]
    refine ⟨?_, h.continuous.continuousOn, fun t _ => h1 t, fun s _ => h0 s, fun _ s _ => zp s, ⟨1, one_pos, K, fun p hp => ⟨fun _ => ?_, fun _ => ?_⟩⟩, ?_, ?_⟩
    · obtain ⟨D, hD, hpot⟩ := Corner.potential_bound m n 0 0
      set κ : ℝ := 4 * (m : ℝ) ^ 2 - 1
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
      have hBm := measurableSet_box 1 1
      have hgm : Measurable (img m n F) := (hc.measurable.const_mul 2).add ((measurable_potential m n 0 0).mul h.continuous.measurable)
      have hb : ∀ p ∈ box 1 1, |img m n F p| ≤ 2 * M + (2 * D + 2 * |κ| * (1 / ε)) * K := fun p hp => by
        have hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi := ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, by linarith [hp.2.2]⟩⟩
        have a1 : |Fm F p| ≤ M := hM p hp'
        have a2 : |V m n p * F p| ≤ (2 * D + 2 * |κ| * (1 / ε)) * K := by
          by_cases h2 : p.1 ^ 2 + p.2 ^ 2 < ε
          · rw [he p h2, mul_zero, abs_zero]; positivity
          · rw [not_lt] at h2
            have c1 : cw p ≤ 1 / ε := by
              have hr : 0 < p.1 ^ 2 + p.2 ^ 2 := hε.trans_le h2
              have : cw p ≤ 1 / (p.1 ^ 2 + p.2 ^ 2) := by
                rw [cw, div_le_div_iff₀ (by positivity) hr]
                nlinarith [sq_nonneg (p.1 - p.2), mul_pos hr hr]
              exact this.trans (one_div_le_one_div_of_le hε h2)
            have c0 : 0 ≤ cw p := cw_nonneg hp.1.1.le hp.2.1.le
            have c2 : |V m n p| ≤ 2 * D + 2 * |κ| * (1 / ε) := by
              have e : V m n p = 2 * (V m n p / 2 + κ * cw p) - 2 * (κ * cw p) := by ring
              have c3 := hpot p hp
              have c4 : |κ * cw p| ≤ |κ| * (1 / ε) := by rw [abs_mul, abs_of_nonneg c0]; exact mul_le_mul_of_nonneg_left c1 (abs_nonneg _)
              rw [e]
              refine (abs_sub _ _).trans ?_
              rw [abs_mul, abs_mul, abs_two]
              have c5 : |V m n p / 2 + κ * cw p| ≤ D := c3
              linarith
            rw [abs_mul]
            refine mul_le_mul c2 ((b1 p ⟨hp'.1.1, hp'.2⟩).trans (mul_le_of_le_one_right hK0 hp.1.2)) (abs_nonneg _) (by positivity)
        rw [img]
        refine (abs_add_le _ _).trans (add_le_add ?_ a2)
        rw [abs_mul, abs_two]; linarith
      have e : img m n F =ᵐ[volume.restrict strip] (box 1 1).indicator (img m n F) := by
        filter_upwards [ae_restrict_mem measurableSet_strip] with p hp
        by_cases h2 : p ∈ box 1 1
        · rw [indicator_of_mem h2]
        · rw [indicator_of_notMem h2]
          refine img_zero m n hz ?_
          by_contra h3
          rw [not_or, not_lt, not_lt] at h3
          exact h2 ⟨⟨hp.1, h3.1⟩, ⟨hp.2.1, h3.2⟩⟩
      refine MemLp.ae_eq e.symm ?_
      refine MemLp.mono_measure Measure.restrict_le_self ((memLp_indicator_iff_restrict hBm.nullMeasurableSet).2 ?_)
      have : IsFiniteMeasure (volume.restrict (box 1 1)) := ⟨by
        rw [Measure.restrict_apply_univ, box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; simp⟩
      exact MemLp.of_bound hgm.aestronglyMeasurable _ ((ae_restrict_mem hBm).mono fun p hp => by rw [Real.norm_eq_abs]; exact hb p hp)
    · rw [Real.rpow_one]
      refine (b1 p hp).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      rw [Prod.dist_eq]; exact (le_abs_self _).trans (by rw [← Real.dist_0_eq_abs]; exact le_max_left _ _)
    · rw [Real.rpow_one]
      refine (b1 p hp).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      rw [Prod.dist_eq]; exact (le_abs_self _).trans (by rw [← Real.dist_0_eq_abs]; exact le_max_left _ _)
    · intro s t hs ht
      rw [hmix]
      exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    · intro s t hs ht
      rw [hmix, dprim_eq h h0 h1 hs ht.1]
  · have h2 := b3 s hs.1 t ht t' ht'
    have h3 : |t - t'| ≤ 4 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2, Real.pi_le_four]
    rw [← sq_abs]
    calc _ ≤ (K * |t - t'|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = K ^ 2 * (|t - t'| * |t - t'|) := by ring
      _ ≤ K ^ 2 * (4 * |t - t'|) := by gcongr
      _ = 1 * (4 * K ^ 2) * |t - t'| := by ring
      _ ≤ _ := by gcongr; linarith [hs.1]
  · have hp' : p ∈ closedStrip := ⟨hp.1.1.le, hp.2.1.le, by linarith [hp.2.2]⟩
    have h12 := mul_pos hp.1.1 hp.2.1
    have h13 : p.1 * p.2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    rw [show 4 * K ^ 2 = (2 * K) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h2 : |F p| ≤ K * (p.1 * p.2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt h12.le]
      calc |F p| ^ 2 = |F p| * |F p| := by ring
        _ ≤ (K * p.1) * (K * p.2) := mul_le_mul (b1 p hp') (b2 p hp') (abs_nonneg _) (mul_nonneg hK0 hp.1.1.le)
        _ = _ := by ring
    refine h2.trans (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge h12 h13 (by norm_num)) (by positivity) (by positivity))
  · rw [hz _ (Or.inr (by simp only; linarith [hp.2.2])), abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (mul_pos hp.1.1 hp.2.1).le _)

theorem fm_of (h : ContDiff ℝ 2 F) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {S : ℝ × ℝ → ℝ} (hS : ∀ q ∈ U, HasDerivAt (fun x => F (x, q.2)) (S q) q.1) {p : ℝ × ℝ} (hp : p ∈ U)
    {M : ℝ} (hM : HasDerivAt (fun y => S (p.1, y)) M p.2) : Fm F p = M := by
  refine (fm_deriv h p.1 p.2).unique (hM.congr_of_eventuallyEq ?_)
  have : Tendsto (fun y : ℝ => (p.1, y)) (𝓝 p.2) (𝓝 p) := (continuous_const.prodMk continuous_id).tendsto p.2
  filter_upwards [this.eventually (hU.mem_nhds hp)] with y hy
  exact (fs_deriv h p.1 y).unique (hS _ hy)

end PrescribedMean.LeftSmooth
