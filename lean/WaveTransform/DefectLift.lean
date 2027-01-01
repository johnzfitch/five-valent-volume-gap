/-
The defect of the mean map, part 2: the lift `J : L²(K) → L²(I × (0, π))` and the theorem from two facts: the means on `K` are everything with a finite cost, and `J* (1 - P) J` is compact.
-/
import WaveTransform.Defect
import PrescribedMean.Defs
import HalfStrip.LocalOp

namespace WaveTransform.Defect

open MeasureTheory Set Filter Topology PrescribedMean HalfStrip HalfStrip.Corner
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {I K : Set ℝ}

theorem cyl_prod (I : Set ℝ) : (volume : Measure (ℝ × ℝ)).restrict (cyl I) = (volume.restrict I).prod (volume.restrict (Ioo 0 Real.pi)) := by
  rw [cyl, Measure.volume_eq_prod, ← Measure.prod_restrict]

/-- The weighted lift `h ↦ w(s) h(s) / √π`. -/
theorem exists_wlift {w : ℝ → ℝ} (hw : AEStronglyMeasurable w (volume.restrict I)) (hw1 : ∀ s, |w s| ≤ 1) : ∃ A : Rad I →L[ℝ] Cyl I,
    (∀ h : Rad I, A h =ᵐ[volume.restrict (cyl I)] fun p => w p.1 * h p.1 / √Real.pi) ∧ ‖A‖ ≤ 1 := by
  have q1 : QuasiMeasurePreserving Prod.fst (volume.restrict (cyl I)) (volume.restrict I) := by
    rw [cyl_prod]; exact Measure.quasiMeasurePreserving_fst
  refine exists_clm (ν := volume.restrict (cyl I)) (fun h (p : ℝ × ℝ) => w p.1 * h p.1 / √Real.pi) zero_le_one (fun h hh => ?_) (fun h h' hh hh' => ?_) (fun a h hh => ?_)
    (fun h h' hh => ?_) fun h hh => ?_
  · simpa only [div_eq_mul_inv, Function.comp_def, Pi.mul_apply] using ((hw.mul hh.aestronglyMeasurable).comp_quasiMeasurePreserving q1).mul_const (√Real.pi)⁻¹
  · exact .of_forall fun p => by simp only; ring
  · exact .of_forall fun p => by simp only; ring
  · filter_upwards [q1.ae hh] with p a1
    rw [a1]
  · rw [cyl_prod, one_pow, ENNReal.ofReal_one, one_mul, lintegral_prod _ (by
      have h3 := (hw.mul hh.aestronglyMeasurable).comp_fst (ν := volume.restrict (Ioo 0 Real.pi))
      have h4 := (h3.aemeasurable.div_const (√Real.pi)).pow_const 2
      exact h4.ennreal_ofReal)]
    refine lintegral_mono fun s => ?_
    simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero]
    rw [← ENNReal.ofReal_mul (sq_nonneg _), div_pow, Real.sq_sqrt Real.pi_pos.le, div_mul_cancel₀ _ Real.pi_ne_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, ← sq_abs (w s)]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (hw1 s))

theorem int_sub (hK : MeasurableSet K) (hKI : K ⊆ I) (f : ℝ → ℝ) : ∫ s in K, f s = ∫ s in I, K.indicator f s := by
  rw [integral_indicator hK, Measure.restrict_restrict hK, inter_eq_self_of_subset_left hKI]

theorem ae_sub (hK : MeasurableSet K) (hKI : K ⊆ I) {P : ℝ → Prop} : (∀ᵐ s ∂volume.restrict K, P s) ↔ ∀ᵐ s ∂volume.restrict I, s ∈ K → P s := by
  rw [← ae_restrict_iff' hK, Measure.restrict_restrict hK, inter_eq_self_of_subset_left hKI]

/-- The extension by zero. -/
theorem exists_ext (hK : MeasurableSet K) (hKI : K ⊆ I) : ∃ A : Rad K →L[ℝ] Rad I, (∀ h : Rad K, A h =ᵐ[volume.restrict I] K.indicator h) ∧ ‖A‖ ≤ 1 := by
  have e : (volume.restrict I).restrict K = volume.restrict K := by rw [Measure.restrict_restrict hK, inter_eq_self_of_subset_left hKI]
  refine exists_clm (fun h => K.indicator h) zero_le_one (fun h hh => ?_) (fun h h' hh hh' => ?_) (fun a h hh => ?_) (fun h h' hh => ?_) fun h hh => ?_
  · refine (aestronglyMeasurable_indicator_iff hK).2 ?_
    rw [e]; exact hh.aestronglyMeasurable
  · exact .of_forall fun s => by by_cases hs : s ∈ K <;> simp [hs]
  · exact .of_forall fun s => by by_cases hs : s ∈ K <;> simp [hs]
  · rw [← e] at hh
    filter_upwards [(ae_restrict_iff' hK).1 hh] with s a1
    by_cases hs : s ∈ K
    · rw [indicator_of_mem hs, indicator_of_mem hs, a1 hs]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs]
  · rw [one_pow, ENNReal.ofReal_one, one_mul, ← e, ← lintegral_indicator hK]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ K <;> simp [hs]

/-- The lift from `K`. -/
noncomputable def lift (hK : MeasurableSet K) (hKI : K ⊆ I) : Rad K →L[ℝ] Cyl I :=
  (exists_wlift (I := I) (w := fun _ => 1) aestronglyMeasurable_const (by simp)).choose ∘L (exists_ext hK hKI).choose

theorem lift_ae (hK : MeasurableSet K) (hKI : K ⊆ I) (h : Rad K) :
    lift hK hKI h =ᵐ[volume.restrict (cyl I)] K.indicator (fun y => h y / √Real.pi) ∘ Prod.fst := by
  have q1 : QuasiMeasurePreserving Prod.fst (volume.restrict (cyl I)) (volume.restrict I) := by
    rw [cyl_prod]; exact Measure.quasiMeasurePreserving_fst
  filter_upwards [(exists_wlift (I := I) (w := fun _ => 1) aestronglyMeasurable_const (by simp)).choose_spec.1 ((exists_ext hK hKI).choose h), q1.ae ((exists_ext hK hKI).choose_spec.1 h)] with p a1 a2
  refine a1.trans ?_
  rw [a2, Function.comp]
  by_cases hs : p.1 ∈ K <;> simp [hs]

/-- The pairing with a lift. -/
theorem inner_lift (hK : MeasurableSet K) (hKI : K ⊆ I) {Z : Cyl I} {h : Rad K} (hm : IsMean K Z h) (h' : Rad K) : inner ℝ Z (lift hK hKI h') = inner ℝ h h' := by
  have h1 : Integrable (fun p : ℝ × ℝ => (Z : ℝ × ℝ → ℝ) p * K.indicator (fun y => h' y / √Real.pi) p.1) ((volume.restrict I).prod (volume.restrict (Ioo 0 Real.pi))) := by
    rw [← cyl_prod]
    refine (L2.integrable_inner (𝕜 := ℝ) Z (lift hK hKI h')).congr ?_
    filter_upwards [lift_ae hK hKI h'] with p a1
    rw [a1]; simp [mul_comm]
  have h2 : inner ℝ Z (lift hK hKI h') = ∫ p, (Z : ℝ × ℝ → ℝ) p * K.indicator (fun y => h' y / √Real.pi) p.1 ∂((volume.restrict I).prod (volume.restrict (Ioo 0 Real.pi))) := by
    rw [← cyl_prod, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [lift_ae hK hKI h'] with p a1
    rw [a1]; simp [mul_comm]
  rw [h2, integral_prod _ h1, L2.inner_def, int_sub hK hKI]
  refine integral_congr_ae ?_
  have h3 : ∀ᵐ s ∂volume.restrict I, s ∈ K → h s = (∫ t in Ioo 0 Real.pi, (Z : ℝ × ℝ → ℝ) (s, t)) / √Real.pi := (ae_sub hK hKI).1 hm
  filter_upwards [h3] with s a1
  rw [integral_mul_const]
  by_cases hs : s ∈ K
  · rw [indicator_of_mem hs, indicator_of_mem hs, a1 hs]; simp; ring
  · simp [hs]

theorem norm_lift (hK : MeasurableSet K) (hKI : K ⊆ I) (h : Rad K) : ‖lift hK hKI h‖ = ‖h‖ := by
  have h1 : IsMean K (lift hK hKI h) h := by
    have h2 : ∀ᵐ p ∂((volume.restrict I).prod (volume.restrict (Ioo 0 Real.pi))), lift hK hKI h p = K.indicator (fun y => h y / √Real.pi) p.1 := by
      rw [← cyl_prod]; exact lift_ae hK hKI h
    have h3 := Measure.ae_ae_of_ae_prod h2
    refine (ae_sub hK hKI).2 ?_
    filter_upwards [h3] with s a1 a2
    rw [integral_congr_ae a1]
    have h0 : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have h4 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    simp only [indicator_of_mem a2, integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter, Real.volume_real_Ioo, sub_zero, smul_eq_mul]
    rw [max_eq_left Real.pi_pos.le, eq_div_iff h4, mul_div_assoc', eq_div_iff h4]
    rw [mul_assoc, h0]; ring
  have h5 := inner_lift hK hKI h1 h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h5
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h5

/-- A finite cost gives the bound that `exists_defect` needs. -/
theorem bound_of_cost (hK : MeasurableSet K) (hKI : K ⊆ I) {G : Submodule ℝ (Cyl I × Cyl I)} (hc : cost G K < ⊤) :
    ∃ C, ∀ h : Rad K, ∃ Z ∈ zeroModes G, inner ℝ Z (lift hK hKI h) = ‖h‖ ^ 2 ∧ ‖Z‖ ≤ C * ‖h‖ := by
  refine ⟨(cost G K).toReal + 1, fun h => ?_⟩
  rcases eq_or_ne h 0 with rfl | hh
  · exact ⟨0, zero_mem _, by simp, by simp⟩
  have hn : ‖h‖ ≠ 0 := norm_ne_zero_iff.2 hh
  have hu : ‖‖h‖⁻¹ • h‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h1 : leastNorm G K (‖h‖⁻¹ • h) < cost G K + 1 := (le_iSup₂ (f := fun (h : Rad K) (_ : h ∈ {h : Rad K | ‖h‖ = 1}) => leastNorm G K h) _ hu).trans_lt
    (ENNReal.lt_add_right hc.ne one_ne_zero)
  obtain ⟨Z, hZ⟩ := iInf_lt_iff.1 h1
  obtain ⟨⟨h2, h3⟩, h4⟩ := iInf_lt_iff.1 hZ
  have h5 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hc.ne, ENNReal.one_ne_top⟩) h4.le
  rw [toReal_enorm, ENNReal.toReal_add hc.ne ENNReal.one_ne_top, ENNReal.toReal_one] at h5
  refine ⟨‖h‖ • Z, Submodule.smul_mem _ _ h2, ?_, ?_⟩
  · rw [real_inner_smul_left, inner_lift hK hKI h3, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  · rw [norm_smul, norm_norm, mul_comm]; gcongr

/-- The theorem from a finite cost and compactness. -/
theorem defect_of_compact (hK : MeasurableSet K) (hKI : K ⊆ I) {G : Submodule ℝ (Cyl I × Cyl I)} (hc : cost G K < ⊤) [(zeroModes G).HasOrthogonalProjection]
    (hq : IsCompactOperator (ContinuousLinearMap.adjoint (lift hK hKI) ∘L off (zeroModes G) (lift hK hKI))) :
    ∃ B : Rad K →L[ℝ] Rad K, B.IsPositive ∧ IsCompactOperator B ∧ ‖B‖ < 1 ∧
      ∀ (h : Rad K) (L : Cyl I), L =ᵐ[volume.restrict (cyl I)] K.indicator (fun y => h y / √Real.pi) ∘ Prod.fst →
        inner ℝ h (B h) = Metric.infDist L (zeroModes G : Set (Cyl I)) ^ 2 := by
  obtain ⟨C, hC⟩ := bound_of_cost hK hKI hc
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_defect (zeroModes G) (lift hK hKI) (norm_lift hK hKI) hC hq
  refine ⟨B, h1, h2, h3, fun h L hL => ?_⟩
  rw [Lp.ext (hL.trans (lift_ae hK hKI h).symm)]; exact h4 h

end WaveTransform.Defect
