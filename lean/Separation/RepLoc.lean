/-
The forward half of "Completeness of Separation", regularity: a locally integrable function `K` with `∂_w² K = q K` in the sense of distributions is
`f₁ ḡ₁ + f₂ ḡ₂` near each compact part of the domain, with holomorphic `g₁`, `g₂` and a fundamental system `f₁`, `f₂`.
-/
import Separation.Wirt

namespace Separation.Rep

open MeasureTheory Set Filter Topology Complex Separation.Cauchy Separation.Wirt PhaseRule.LinearTest ComplexConjugate

/-- The weight that the cut-off leaves. -/
noncomputable def mw (η : ℝ × ℝ → ℂ) (f : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := pd (pd η) p * f (wc p) + 2 * pd η p * deriv f (wc p)

/-- The holomorphic coefficient. -/
noncomputable def GG (M : ℝ × ℝ → ℂ) (ζ : ℂ) : ℂ := ∫ w, conj (M w) * (Real.pi * (wc w - ζ))⁻¹

variable {M : ℝ × ℝ → ℂ} {O : Set (ℝ × ℝ)} {ε : ℝ}

lemma norm_ker {p : ℝ × ℝ} (hε : 0 < ε) (h : ε ≤ ‖p‖) : ‖Cauchy.ker p‖ ≤ (Real.pi * ε)⁻¹ := by
  unfold Cauchy.ker
  rw [norm_inv, norm_mul, RCLike.norm_conj, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have := Real.pi_pos
  have h1 := h.trans (norm_le_wc p)
  gcongr

lemma meas_ker : Measurable Cauchy.ker := Measurable.inv ((continuous_const.mul (continuous_conj.comp continuous_wc)).measurable)

/-- The exchange of the integrals. -/
theorem fubini (hM : Integrable M) (hε : 0 < ε) (hd : ∀ w, M w ≠ 0 → ∀ z ∈ O, ε ≤ ‖w - z‖) {h : ℝ × ℝ → ℂ} (hh : Integrable h) (hO : ∀ z, h z ≠ 0 → z ∈ O) :
    ∫ w, M w * tr h w = ∫ z, h z * conj (GG M (wc z)) := by
  have hint : Integrable (Function.uncurry fun w z => M w * (h z * Cauchy.ker (w - z))) (volume.prod volume) := by
    refine ((hM.mul_prod hh).const_mul (((Real.pi * ε)⁻¹ : ℝ) : ℂ)).mono ?_ (ae_of_all _ fun x => ?_)
    · exact (hM.1.comp_fst).mul ((hh.1.comp_snd).mul (meas_ker.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
    · obtain ⟨w, z⟩ := x
      simp only [Function.uncurry]
      by_cases h1 : M w = 0
      · rw [h1]; simp
      by_cases h2 : h z = 0
      · rw [h2]; simp
      have h3 := norm_ker hε (hd w h1 z (hO z h2))
      have h4 := Real.pi_pos
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc _ = ‖Cauchy.ker (w - z)‖ * (‖M w‖ * ‖h z‖) := by ring
        _ ≤ _ := by gcongr
  unfold tr
  calc _ = ∫ w, ∫ z, M w * (h z * Cauchy.ker (w - z)) := integral_congr_ae (ae_of_all _ fun w => (integral_const_mul _ _).symm)
    _ = ∫ z, ∫ w, M w * (h z * Cauchy.ker (w - z)) := integral_integral_swap hint
    _ = _ := integral_congr_ae (ae_of_all _ fun z => by
        dsimp only
        unfold GG
        rw [← integral_conj, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only
        rw [map_mul, conj_conj, map_inv₀, map_mul, conj_ofReal, ← wc_sub]
        unfold Cauchy.ker; ring)

/-- The coefficient is holomorphic. -/
theorem GG_holo (hM : Integrable M) (hO : IsOpen O) (hε : 0 < ε) (hd : ∀ w, M w ≠ 0 → ∀ z ∈ O, ε ≤ ‖w - z‖) : DifferentiableOn ℂ (GG M) {ζ | (ζ.re, ζ.im) ∈ O} := by
  intro ζ₀ h0
  have hpi := Real.pi_pos
  have hOc : IsOpen {ζ : ℂ | (ζ.re, ζ.im) ∈ O} := hO.preimage (by fun_prop : Continuous fun ζ : ℂ => (ζ.re, ζ.im))
  have hwc : ∀ ζ : ℂ, wc (ζ.re, ζ.im) = ζ := fun ζ => by unfold wc; exact re_add_im ζ
  have hnz : ∀ w, M w ≠ 0 → ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ O → ε ≤ ‖wc w - ζ‖ := fun w hw ζ hζ => by
    have h1 := (hd w hw _ hζ).trans (norm_le_wc _)
    rwa [wc_sub, hwc] at h1
  have hmeas : ∀ ζ : ℂ, AEStronglyMeasurable (fun w => conj (M w) * (Real.pi * (wc w - ζ))⁻¹) volume := fun ζ =>
    (continuous_conj.comp_aestronglyMeasurable hM.1).mul (Measurable.inv (continuous_const.mul (continuous_wc.sub continuous_const)).measurable).aestronglyMeasurable
  have hF := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (ℝ × ℝ))) (𝕜 := ℂ) (F := fun ζ w => conj (M w) * (Real.pi * (wc w - ζ))⁻¹)
    (F' := fun ζ w => conj (M w) * (Real.pi / (Real.pi * (wc w - ζ)) ^ 2)) (x₀ := ζ₀) (s := {ζ | (ζ.re, ζ.im) ∈ O}) (bound := fun w => ‖M w‖ * (Real.pi / (Real.pi * ε) ^ 2))
    (hOc.mem_nhds h0) (Eventually.of_forall hmeas) ?_ ?_ (ae_of_all _ fun w ζ hζ => ?_) (hM.norm.mul_const _) (ae_of_all _ fun w ζ hζ => ?_)
  · exact hF.2.differentiableAt.differentiableWithinAt
  · refine (hM.norm.mul_const (Real.pi * ε)⁻¹).mono' (hmeas ζ₀) (ae_of_all _ fun w => ?_)
    by_cases hw : M w = 0
    · rw [hw]; simp
    rw [norm_mul, RCLike.norm_conj, norm_inv, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hpi]
    have := hnz w hw ζ₀ h0
    gcongr
  · exact (continuous_conj.comp_aestronglyMeasurable hM.1).mul (Measurable.div measurable_const ((continuous_const.mul (continuous_wc.sub continuous_const)).measurable.pow_const 2)).aestronglyMeasurable
  · by_cases hw : M w = 0
    · rw [hw]; simp
    rw [norm_mul, RCLike.norm_conj, norm_div, norm_pow, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hpi]
    have := hnz w hw ζ hζ
    gcongr
  · by_cases hw : M w = 0
    · simp only [hw, map_zero, zero_mul]; exact hasDerivAt_const _ _
    have h1 : (Real.pi : ℂ) * (wc w - ζ) ≠ 0 := by
      refine mul_ne_zero (by exact_mod_cast hpi.ne') fun h2 => ?_
      have := hnz w hw ζ hζ
      rw [h2, norm_zero] at this; linarith
    have h2 : HasDerivAt (fun ζ => (Real.pi : ℂ) * (wc w - ζ)) (Real.pi * (-1)) ζ := ((hasDerivAt_id ζ).const_sub (wc w)).const_mul _
    refine ((h2.fun_inv h1).const_mul (conj (M w))).congr_deriv ?_
    ring

variable {Ω : Set ℂ} {q f f₁ f₂ : ℂ → ℂ} {K : ℝ × ℝ → ℝ} {η : ℝ × ℝ → ℂ}

lemma mw_supp : ∀ p, p ∉ tsupport η → mw η f p = 0 := fun p hp => by
  have h1 : pd η p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (pd_supp h)
  have h2 : pd (pd η) p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (pd_supp (pd_supp h))
  unfold mw; rw [h1, h2]; ring

lemma mw_near {w z : ℝ × ℝ} (h1 : ∀ w, ‖w - z‖ < ε → η w = 1) (hw : ‖w - z‖ < ε) : mw η f w = 0 := by
  have h2 : ∀ᶠ x in 𝓝 w, ‖x - z‖ < ε := (by fun_prop : Continuous fun x : ℝ × ℝ => ‖x - z‖).continuousAt.eventually_lt continuousAt_const hw
  have h3 : ∀ x, ‖x - z‖ < ε → pd η x = 0 := fun x hx => by
    have h2 : ∀ᶠ x in 𝓝 x, ‖x - z‖ < ε := (by fun_prop : Continuous fun x : ℝ × ℝ => ‖x - z‖).continuousAt.eventually_lt continuousAt_const hx
    rw [pd_congr (v := fun _ => 1) (h2.mono h1), pd_const]
  have h4 : pd (pd η) w = 0 := by rw [pd_congr (v := fun _ => 0) (h2.mono h3), pd_const]
  unfold mw; rw [h3 w hw, h4]; ring

lemma mw_int (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hK : LocallyIntegrableOn K (wc ⁻¹' Ω)) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ wc ⁻¹' Ω) : Integrable fun p => (K p : ℂ) * mw η f p := by
  have h1 : IntegrableOn (fun p => (K p : ℂ)) (tsupport η) := (hK.integrableOn_compact_subset hs hc.isCompact).ofReal
  have hη' : ContDiff ℝ (⊤ : ℕ∞) (pd η) := contDiff_iff_contDiffAt.2 fun p => pd_smooth hη.contDiffAt
  have hη'' : ContDiff ℝ (⊤ : ℕ∞) (pd (pd η)) := contDiff_iff_contDiffAt.2 fun p => pd_smooth hη'.contDiffAt
  have h2 : Continuous (mw η f) := by
    have e1 := cut_smooth hη'' ((pd_supp.trans pd_supp).trans hs) fun p hp => holo_smooth hΩ hf hp
    have e2 := cut_smooth hη' (pd_supp.trans hs) fun p hp => holo_smooth hΩ (hf.deriv hΩ) hp
    have e3 : Continuous fun p => pd (pd η) p * f (wc p) + 2 * (pd η p * deriv f (wc p)) := e1.continuous.add (continuous_const.mul e2.continuous)
    refine e3.congr fun p => ?_
    unfold mw; ring
  have h3 := h1.mul_continuousOn h2.continuousOn hc.isCompact
  refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1 h3
  by_contra h
  exact hp (by dsimp only; rw [mw_supp p h, mul_zero])

/-- **The local form.** -/
theorem exists_local (hΩ : IsOpen Ω) (h1 : Sol Ω q f₁) (h2 : Sol Ω q f₂) (hw : ∀ w ∈ Ω, wr f₁ f₂ w = 1) (hK : LocallyIntegrableOn K (wc ⁻¹' Ω))
    (hW : ∀ χ : ℝ × ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ wc ⁻¹' Ω → ∫ p, (K p : ℂ) * (pd (pd χ) p - q (wc p) * χ p) = 0)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ wc ⁻¹' Ω) (hO : IsOpen O) (hε : 0 < ε) (hO1 : ∀ z ∈ O, ∀ w, ‖w - z‖ < ε → η w = 1) :
    ∃ g₁ g₂ : ℂ → ℂ, DifferentiableOn ℂ g₁ {ζ | (ζ.re, ζ.im) ∈ O} ∧ DifferentiableOn ℂ g₂ {ζ | (ζ.re, ζ.im) ∈ O} ∧
      ∀ᵐ p, p ∈ O → (K p : ℂ) = f₁ (wc p) * conj (g₁ (wc p)) + f₂ (wc p) * conj (g₂ (wc p)) := by
  have hOU : O ⊆ wc ⁻¹' Ω := fun z hz => hs (subset_tsupport _ (by rw [Function.mem_support, hO1 z hz z (by simpa using hε)]; exact one_ne_zero))
  set M₁ := fun p => (K p : ℂ) * mw η f₁ p with hM1
  set M₂ := fun p => (K p : ℂ) * mw η f₂ p with hM2
  have i1 : Integrable M₁ := mw_int hΩ h1.1 hK hη hc hs
  have i2 : Integrable M₂ := mw_int hΩ h2.1 hK hη hc hs
  have hd : ∀ f : ℂ → ℂ, ∀ w, (K w : ℂ) * mw η f w ≠ 0 → ∀ z ∈ O, ε ≤ ‖w - z‖ := fun f w hne z hz => by
    by_contra hlt
    exact hne (by rw [mw_near (hO1 z hz) (not_le.1 hlt), mul_zero])
  have g1 := GG_holo i1 hO hε (hd f₁)
  have g2 := GG_holo i2 hO hε (hd f₂)
  refine ⟨fun ζ => -GG M₂ ζ, GG M₁, g2.neg, g1, ?_⟩
  have hwcO : ∀ p ∈ O, wc p ∈ {ζ : ℂ | (ζ.re, ζ.im) ∈ O} := fun p hp => by simpa [wc] using hp
  have hOc : IsOpen {ζ : ℂ | (ζ.re, ζ.im) ∈ O} := hO.preimage (by fun_prop : Continuous fun ζ : ℂ => (ζ.re, ζ.im))
  set k₀ : ℝ × ℝ → ℂ := fun p => f₁ (wc p) * conj (-GG M₂ (wc p)) + f₂ (wc p) * conj (GG M₁ (wc p)) with hk0
  have hk0c : ContinuousOn k₀ O := by
    have cw : ContinuousOn wc O := continuous_wc.continuousOn
    exact ((h1.1.continuousOn.comp cw hOU).mul (continuous_conj.comp_continuousOn (g2.neg.continuousOn.comp cw hwcO))).add
      ((h2.1.continuousOn.comp cw hOU).mul (continuous_conj.comp_continuousOn (g1.continuousOn.comp cw hwcO)))
  have hKO : LocallyIntegrableOn (fun p => (K p : ℂ)) O := fun x hx => by
    obtain ⟨s, h3, h4⟩ := hK.mono_set hOU x hx
    exact ⟨s, h3, h4.ofReal⟩
  have hdiff : LocallyIntegrableOn (fun p => (K p : ℂ) - k₀ p) O := hKO.sub (hk0c.locallyIntegrableOn hO.measurableSet)
  refine (hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff fun g hg hgc hgs => ?_).mono fun p hp hpO => sub_eq_zero.1 (hp hpO)
  set χ : ℝ × ℝ → ℂ := fun p => (g p : ℂ) with hχ
  have cχ : ContDiff ℝ (⊤ : ℕ∞) χ := ofRealCLM.contDiff.comp hg
  have sχ : HasCompactSupport χ := hgc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have tχ : tsupport χ ⊆ O := (closure_mono fun p hp => by
    rw [Function.mem_support] at hp ⊢; exact fun h => hp (by simp [hχ, h])).trans hgs
  have cf : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f Ω → ContDiff ℝ (⊤ : ℕ∞) fun p => f (wc p) * χ p := fun {f} hf => by
    have h3 := cut_smooth cχ (tχ.trans hOU) fun p hp => holo_smooth hΩ hf hp
    rwa [show (fun p => χ p * f (wc p)) = fun p => f (wc p) * χ p from funext fun p => mul_comm _ _] at h3
  have sf : ∀ f : ℂ → ℂ, HasCompactSupport fun p => f (wc p) * χ p := fun f => sχ.mul_left
  have hC1 := tr_smooth (cf h1.1) (sf f₁)
  have hC2 := tr_smooth (cf h2.1) (sf f₂)
  have hηχ : ∀ p, η p * χ p = χ p := fun p => by
    by_cases hp : p ∈ O
    · rw [hO1 p hp p (by simpa using hε), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hp (tχ h), mul_zero]
  -- the test function
  set Φ : ℝ × ℝ → ℂ := fun p => η p * (f₂ (wc p) * tr (fun p => f₁ (wc p) * χ p) p - f₁ (wc p) * tr (fun p => f₂ (wc p) * χ p) p) with hΦ
  have cΦ : ContDiff ℝ (⊤ : ℕ∞) Φ := cut_smooth hη hs fun p hp =>
    ((holo_smooth hΩ h2.1 hp).mul hC1.contDiffAt).sub ((holo_smooth hΩ h1.1 hp).mul hC2.contDiffAt)
  have sΦ : HasCompactSupport Φ := hc.mul_right
  have tΦ : tsupport Φ ⊆ tsupport η := closure_mono fun p hp => by
    rw [Function.mem_support] at hp ⊢; exact fun h => hp (by simp [hΦ, h])
  have e0 := hW Φ cΦ sΦ (tΦ.trans hs)
  have e1 : ∀ p, (K p : ℂ) * (pd (pd Φ) p - q (wc p) * Φ p) = M₂ p * tr (fun p => f₁ (wc p) * χ p) p - M₁ p * tr (fun p => f₂ (wc p) * χ p) p + (K p : ℂ) * χ p := fun p => by
    by_cases hp : wc p ∈ Ω
    · rw [source hΩ h1 h2 hw hη hC1 hC2 (pd_tr_eq (cf h1.1) (sf f₁)) (pd_tr_eq (cf h2.1) (sf f₂)) hηχ hp]
      simp only [hM1, hM2, mw]; ring
    · have h3 : p ∉ tsupport η := fun h => hp (hs h)
      have h4 : p ∉ tsupport Φ := fun h => h3 (tΦ h)
      have h5 : χ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hOU (tχ h))
      simp only [hM1, hM2]
      rw [mw_supp p h3, mw_supp p h3, h5, image_eq_zero_of_notMem_tsupport h4, image_eq_zero_of_notMem_tsupport fun h => h4 (pd_supp (pd_supp h))]
      ring
  have ih : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f Ω → Integrable fun p => f (wc p) * χ p := fun hf => (cf hf).continuous.integrable_of_hasCompactSupport (sf _)
  have hz : ∀ (f : ℂ → ℂ) z, f (wc z) * χ z ≠ 0 → z ∈ O := fun f z hne => tχ (subset_tsupport _ (right_ne_zero_of_mul hne))
  have F1 := fubini i2 hε (hd f₂) (ih h1.1) (hz f₁)
  have F2 := fubini i1 hε (hd f₁) (ih h2.1) (hz f₂)
  have bd : ∀ {h : ℝ × ℝ → ℂ} {M : ℝ × ℝ → ℂ}, Integrable M → (∀ p, p ∉ tsupport η → M p = 0) → Continuous h → Integrable fun p => M p * h p := fun {h M} hM h0 hh => by
    have h3 := hM.integrableOn (s := tsupport η) |>.mul_continuousOn hh.continuousOn hc.isCompact
    exact (integrableOn_iff_integrable_of_support_subset fun p hp => by
      by_contra h; exact hp (by dsimp only; rw [h0 p h, zero_mul])).1 h3
  have j1 := bd i2 (fun p h => by simp only [hM2]; rw [mw_supp p h, mul_zero]) hC1.continuous
  have j2 := bd i1 (fun p h => by simp only [hM1]; rw [mw_supp p h, mul_zero]) hC2.continuous
  have j3 : Integrable fun p => (K p : ℂ) * χ p := by
    have h3 := (hKO.integrableOn_compact_subset tχ sχ.isCompact).mul_continuousOn cχ.continuous.continuousOn sχ.isCompact
    exact (integrableOn_iff_integrable_of_support_subset fun p hp => by
      by_contra h; exact hp (by dsimp only; rw [image_eq_zero_of_notMem_tsupport h, mul_zero])).1 h3
  have j4 : Integrable fun p => k₀ p * χ p := by
    have h3 := ((hk0c.mono tχ).integrableOn_compact (μ := volume) sχ.isCompact).mul_continuousOn cχ.continuous.continuousOn sχ.isCompact
    exact (integrableOn_iff_integrable_of_support_subset fun p hp => by
      by_contra h; exact hp (by dsimp only; rw [image_eq_zero_of_notMem_tsupport h, mul_zero])).1 h3
  have j12 : Integrable fun p => M₂ p * tr (fun p => f₁ (wc p) * χ p) p - M₁ p * tr (fun p => f₂ (wc p) * χ p) p := j1.sub j2
  rw [integral_congr_ae (ae_of_all _ e1), integral_add j12 j3, integral_sub j1 j2, F1, F2] at e0
  have k1 : Integrable fun z => f₁ (wc z) * χ z * conj (GG M₂ (wc z)) := by
    have h5 : ContinuousOn (fun z => f₁ (wc z) * conj (GG M₂ (wc z))) (tsupport χ) := ((h1.1.continuousOn.comp continuous_wc.continuousOn hOU).mul
      (continuous_conj.comp_continuousOn (g2.continuousOn.comp continuous_wc.continuousOn hwcO))).mono tχ
    have h3 := (h5.integrableOn_compact (μ := volume) sχ.isCompact).mul_continuousOn cχ.continuous.continuousOn sχ.isCompact
    refine ((integrableOn_iff_integrable_of_support_subset fun p hp => by
      by_contra h; exact hp (by dsimp only; rw [image_eq_zero_of_notMem_tsupport h, mul_zero])).1 h3).congr (ae_of_all _ fun z => ?_)
    ring
  have e2 : ∫ p, k₀ p * χ p = -(∫ z, f₁ (wc z) * χ z * conj (GG M₂ (wc z))) + ∫ z, f₂ (wc z) * χ z * conj (GG M₁ (wc z)) := by
    have h3 : ∀ p, f₂ (wc p) * χ p * conj (GG M₁ (wc p)) = k₀ p * χ p + f₁ (wc p) * χ p * conj (GG M₂ (wc p)) := fun p => by simp only [hk0, map_neg]; ring
    have h4 := (integral_congr_ae (ae_of_all _ h3)).trans (integral_add j4 k1)
    linear_combination -h4
  have e3 : ∀ p, g p • ((K p : ℂ) - k₀ p) = (K p : ℂ) * χ p - k₀ p * χ p := fun p => by simp only [hχ, real_smul]; ring
  rw [integral_congr_ae (ae_of_all _ e3), integral_sub j3 j4, e2]
  linear_combination e0

end Separation.Rep
