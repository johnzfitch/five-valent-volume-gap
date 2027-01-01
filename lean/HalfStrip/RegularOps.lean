/-
Operators on `L²` of a box that act on the double primitive `I h` by multiplication with a weight `α(s) - φ(s) ψ(t)`, or by the subtraction
of its value on the wall `t = T`: for the density of the test functions away from the corners (Lemma 4.1 of `patterns.tex`). Nothing here
depends on the parameters of the strip.
-/
import HalfStrip.LocalApprox

namespace HalfStrip.Corner

open MeasureTheory Set
open scoped ENNReal

/-- The primitive in the second variable, up to the end point `c(t)`. -/
noncomputable def tprim (c : ℝ → ℝ) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ y in Ioc 0 (c p.2), h (p.1, y)

theorem ae_fst {S T : ℝ} {P : ℝ → Prop} (h : ∀ᵐ x ∂volume.restrict (Ioc 0 S), P x) : ∀ᵐ p ∂volume.restrict (box S T), P p.1 := by
  rw [restrict_box_eq]; exact Measure.quasiMeasurePreserving_fst.ae h

theorem tslice_integrable {S T : ℝ} {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box S T)) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 S), IntegrableOn (fun y => h (x, y)) (Ioc 0 T) := by
  rw [IntegrableOn, restrict_box_eq] at hh; exact hh.prod_right_ae

theorem tslice_congr {S T : ℝ} {h h' : ℝ × ℝ → ℝ} (hh : h =ᵐ[volume.restrict (box S T)] h') :
    ∀ᵐ x ∂volume.restrict (Ioc 0 S), ∀ᵐ y ∂volume.restrict (Ioc 0 T), h (x, y) = h' (x, y) := by
  rw [restrict_box_eq] at hh
  exact Measure.ae_ae_of_ae_prod hh

section Tprim

variable {S T : ℝ} {c : ℝ → ℝ}

theorem tprim_congr (hc : ∀ t ∈ Ioc 0 T, c t ≤ T) {h h' : ℝ × ℝ → ℝ} (hh : h =ᵐ[volume.restrict (box S T)] h') :
    tprim c h =ᵐ[volume.restrict (box S T)] tprim c h' := by
  filter_upwards [ae_fst (T := T) (tslice_congr hh), ae_restrict_mem (measurableSet_box S T)] with p h1 h2
  exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (hc _ h2.2)) le_rfl) h1)

theorem tprim_add (hc : ∀ t ∈ Ioc 0 T, c t ≤ T) {h h' : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box S T)) (hh' : IntegrableOn h' (box S T)) :
    tprim c (fun p => h p + h' p) =ᵐ[volume.restrict (box S T)] fun p => tprim c h p + tprim c h' p := by
  filter_upwards [ae_fst (T := T) (tslice_integrable hh), ae_fst (T := T) (tslice_integrable hh'), ae_restrict_mem (measurableSet_box S T)]
    with p h1 h2 h3
  exact integral_add (h1.mono_set (Ioc_subset_Ioc_right (hc _ h3.2))) (h2.mono_set (Ioc_subset_Ioc_right (hc _ h3.2)))

theorem tprim_const_mul (a : ℝ) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : tprim c (fun q => a * h q) p = a * tprim c h p := integral_const_mul _ _

theorem aestronglyMeasurable_tprim (hm : Measurable c) (hc : ∀ t ∈ Ioc 0 T, c t ≤ T) {h : ℝ × ℝ → ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict (box S T))) : AEStronglyMeasurable (tprim c h) (volume.restrict (box S T)) := by
  have hq : QuasiMeasurePreserving (fun x : (ℝ × ℝ) × ℝ => (x.1.1, x.2))
      ((volume.restrict (box S T)).prod (volume.restrict (Ioc 0 T))) (volume.restrict (box S T)) := by
    rw [restrict_box_eq]
    exact Measure.quasiMeasurePreserving_fst.prodMap (QuasiMeasurePreserving.id _)
  have hs : MeasurableSet {x : (ℝ × ℝ) × ℝ | x.2 ∈ Ioc 0 (c x.1.2)} :=
    (measurableSet_lt (f := fun _ : (ℝ × ℝ) × ℝ => (0 : ℝ)) (g := fun x => x.2) (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (f := fun x : (ℝ × ℝ) × ℝ => x.2) (g := fun x => c x.1.2) (by fun_prop) (by fun_prop))
  have h1 := ((hh.comp_quasiMeasurePreserving hq).indicator hs).integral_prod_right'
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_box S T)] with p hp
  have : ∀ x, {x : (ℝ × ℝ) × ℝ | x.2 ∈ Ioc 0 (c x.1.2)}.indicator (h ∘ fun x : (ℝ × ℝ) × ℝ => (x.1.1, x.2)) (p, x) =
      (Ioc 0 (c p.2)).indicator (fun x => h (p.1, x)) x := fun x => rfl
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right (Ioc_subset_Ioc_right (hc _ hp.2)), tprim]

theorem lintegral_tprim_le (hT : 0 ≤ T) (hc : ∀ t ∈ Ioc 0 T, c t ≤ T) {h : ℝ × ℝ → ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict (box S T))) :
    ∫⁻ p in box S T, ENNReal.ofReal (tprim c h p ^ 2) ≤ ENNReal.ofReal (T ^ 2) * ∫⁻ p in box S T, ENNReal.ofReal (h p ^ 2) := by
  have hm : AEMeasurable (fun p => ENNReal.ofReal (h p ^ 2)) ((volume.restrict (Ioc 0 S)).prod (volume.restrict (Ioc 0 T))) := by
    rw [← restrict_box_eq]; exact (hh.aemeasurable.pow_const 2).ennreal_ofReal
  have hsl : ∀ᵐ x ∂volume.restrict (Ioc 0 S), AEStronglyMeasurable (fun y => h (x, y)) (volume.restrict (Ioc 0 T)) := by
    have := hh; rw [restrict_box_eq] at this
    exact this.prodMk_left
  have h1 : ∀ᵐ p ∂volume.restrict (box S T), ENNReal.ofReal (tprim c h p ^ 2) ≤
      ENNReal.ofReal T * ∫⁻ y in Ioc 0 T, ENNReal.ofReal (h (p.1, y) ^ 2) := by
    filter_upwards [ae_fst (T := T) hsl, ae_restrict_mem (measurableSet_box S T)] with p h1 hp
    have h2 : ENNReal.ofReal |tprim c h p| ≤ ∫⁻ y in Ioc 0 T, ENNReal.ofReal |h (p.1, y)| := by
      have := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc 0 (c p.2))) fun y => h (p.1, y)
      simp only [Real.enorm_eq_ofReal_abs] at this
      exact this.trans (lintegral_mono_set (Ioc_subset_Ioc_right (hc _ hp.2)))
    have h3 := sq_lintegral_le (ν := volume.restrict (Ioc 0 T)) (f := fun y => ENNReal.ofReal |h (p.1, y)|) (w := fun _ => 1)
      (continuous_abs.comp_aestronglyMeasurable h1).aemeasurable.ennreal_ofReal (by fun_prop) (by simp)
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
    refine (pow_le_pow_left' h2 2).trans (h3.trans_eq ?_)
    rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    simp only [div_one, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  refine (lintegral_mono_ae h1).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, restrict_box_eq, lintegral_prod _ hm]
  have h2 := lintegral_prod_mul (μ := volume.restrict (Ioc 0 S)) (ν := volume.restrict (Ioc 0 T))
    (f := fun x => ∫⁻ y in Ioc 0 T, ENNReal.ofReal (h (x, y) ^ 2)) (g := fun _ => 1) hm.lintegral_prod_right' (by fun_prop)
  simp only [mul_one] at h2
  rw [h2, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, mul_comm (∫⁻ x in Ioc 0 S, _), ← mul_assoc,
    ← ENNReal.ofReal_mul hT, sq]

theorem memLp_tprim (hT : 0 ≤ T) (hm : Measurable c) (hc : ∀ t ∈ Ioc 0 T, c t ≤ T) {h : ℝ × ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (box S T))) : MemLp (tprim c h) 2 (volume.restrict (box S T)) :=
  memLp_two_of_le hT (aestronglyMeasurable_tprim hm hc hh.aestronglyMeasurable) hh (lintegral_tprim_le hT hc hh.aestronglyMeasurable)

theorem exists_tprim_op (S : ℝ) (hT : 0 ≤ T) (hm : Measurable c) (hc : ∀ t ∈ Ioc 0 T, c t ≤ T) :
    ∃ A : Lp ℝ 2 (volume.restrict (box S T)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S T)),
      ∀ u : Lp ℝ 2 (volume.restrict (box S T)), A u =ᵐ[volume.restrict (box S T)] tprim c u := by
  have hi : ∀ h : ℝ × ℝ → ℝ, MemLp h 2 (volume.restrict (box S T)) → IntegrableOn h (box S T) := fun h hh => hh.integrable one_le_two
  obtain ⟨A, h1, -⟩ := exists_clm (μ := volume.restrict (box S T)) (ν := volume.restrict (box S T)) (tprim c) hT
    (fun h hh => aestronglyMeasurable_tprim hm hc hh.aestronglyMeasurable) (fun h h' hh hh' => tprim_add hc (hi h hh) (hi h' hh'))
    (fun a h _ => .of_forall fun p => tprim_const_mul a h p) (fun h h' hh => tprim_congr hc hh)
    (fun h hh => lintegral_tprim_le hT hc hh.aestronglyMeasurable)
  exact ⟨A, h1⟩

end Tprim

theorem exists_bound_snd {f : ℝ → ℝ} (hf : Continuous f) (S T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ p ∈ box S T, |f p.2| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨|C|, abs_nonneg _, fun p hp => (hC p.2 (Ioc_subset_Icc_self hp.2)).trans (le_abs_self _)⟩

theorem memLp_snd_mul {f : ℝ → ℝ} (hf : Continuous f) {S T : ℝ} {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (box S T))) :
    MemLp (fun p => f p.2 * h p) 2 (volume.restrict (box S T)) := by
  obtain ⟨C, -, hC⟩ := exists_bound_snd hf S T
  exact memLp_two_of_bound hh (hf.comp continuous_snd).aestronglyMeasurable ((ae_restrict_mem (measurableSet_box S T)).mono hC)

/-- The product rule for the double primitive and a weight in the second variable. -/
theorem dprim_weight_snd {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {s t : ℝ} (ht : 0 ≤ t) {h : ℝ × ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (box s t))) :
    dprim (fun q => ψ q.2 * h q + deriv ψ q.2 * tprim id h q) (s, t) = ψ t * dprim h (s, t) := by
  have hhi : Integrable h (volume.restrict (box s t)) := hh.integrable one_le_two
  have h1 : Integrable (fun q => ψ q.2 * h q + deriv ψ q.2 * tprim id h q) (volume.restrict (box s t)) :=
    ((memLp_snd_mul hψ.continuous hh).add (memLp_snd_mul (hψ.continuous_deriv le_rfl)
      (memLp_tprim ht measurable_id (fun x hx => hx.2) hh))).integrable one_le_two
  have hsl := tslice_integrable hhi
  rw [restrict_box_eq] at h1 hhi
  simp only [dprim]
  rw [restrict_box_eq, integral_prod _ h1, integral_prod _ hhi, ← integral_const_mul]
  refine integral_congr_ae (hsl.mono fun x hx => ?_)
  exact integral_cutoff hψ hx

/-- The double primitive of the function that is constant in `t` and has the same integrals over `0 < t < T`. -/
theorem dprim_row {S T : ℝ} (hT : 0 ≤ T) {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (box S T))) {s t : ℝ} (hs : s ≤ S)
    (ht : t ∈ Icc 0 T) : dprim (tprim (fun _ => T) h) (s, t) = t * dprim h (s, T) := by
  have hh' : MemLp h 2 (volume.restrict (box s T)) := hh.mono_measure (Measure.restrict_mono (box_mono hs le_rfl) le_rfl)
  have hhi : Integrable h (volume.restrict (box s T)) := hh'.integrable one_le_two
  have h1 : Integrable (tprim (fun _ => T) h) (volume.restrict (box s t)) :=
    ((memLp_tprim hT measurable_const (fun _ _ => le_rfl) hh').mono_measure
      (Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl)).integrable one_le_two
  rw [restrict_box_eq] at h1 hhi
  simp only [dprim]
  rw [restrict_box_eq, restrict_box_eq, integral_prod _ h1, integral_prod _ hhi, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [tprim, ht.1]

/-- The operator `h ↦ (χ(s) I h)_{st}`. -/
theorem exists_weight_fst {S T : ℝ} (hS : 0 ≤ S) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) :
    ∃ K : Lp ℝ 2 (volume.restrict (box S T)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S T)),
      ∀ u : Lp ℝ 2 (volume.restrict (box S T)), ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, dprim (K u) (s, t) = χ s * dprim u (s, t) := by
  have hd := hχ.continuous_deriv le_rfl
  obtain ⟨C, hC0, hC⟩ := exists_bound_fst hχ.continuous S T
  obtain ⟨D, hD0, hD⟩ := exists_bound_fst hd S T
  obtain ⟨X, hX⟩ := exists_mul_op hC0 (g := fun p => χ p.1) (hχ.continuous.comp continuous_fst).measurable hC
  obtain ⟨Y, hY⟩ := exists_mul_op hD0 (g := fun p => deriv χ p.1) (hd.comp continuous_fst).measurable hD
  obtain ⟨P, hP⟩ := exists_sprim_op (T := T) hS
  refine ⟨X + Y ∘L P, fun u s hs t ht => ?_⟩
  rw [← dprim_cutoff hχ hs.1 ((Lp.memLp u).mono_measure (Measure.restrict_mono (box_mono hs.2 ht.2) le_rfl))]
  refine dprim_congr ?_ hs.2 ht.2
  filter_upwards [Lp.coeFn_add (X u) (Y (P u)), hX u, hY (P u), hP u] with p h1 h2 h3 h4
  change (X u + Y (P u) : Lp ℝ 2 _) p = _
  rw [h1, Pi.add_apply, h2, h3, h4]

/-- The operator `h ↦ (ψ(t) I h)_{st}`. -/
theorem exists_weight_snd (S : ℝ) {T : ℝ} (hT : 0 ≤ T) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) :
    ∃ K : Lp ℝ 2 (volume.restrict (box S T)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S T)),
      ∀ u : Lp ℝ 2 (volume.restrict (box S T)), ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, dprim (K u) (s, t) = χ t * dprim u (s, t) := by
  have hd := hχ.continuous_deriv le_rfl
  obtain ⟨C, hC0, hC⟩ := exists_bound_snd hχ.continuous S T
  obtain ⟨D, hD0, hD⟩ := exists_bound_snd hd S T
  obtain ⟨X, hX⟩ := exists_mul_op hC0 (g := fun p => χ p.2) (hχ.continuous.comp continuous_snd).measurable hC
  obtain ⟨Y, hY⟩ := exists_mul_op hD0 (g := fun p => deriv χ p.2) (hd.comp continuous_snd).measurable hD
  obtain ⟨P, hP⟩ := exists_tprim_op S hT measurable_id fun x hx => hx.2
  refine ⟨X + Y ∘L P, fun u s hs t ht => ?_⟩
  rw [← dprim_weight_snd hχ ht.1 ((Lp.memLp u).mono_measure (Measure.restrict_mono (box_mono hs.2 ht.2) le_rfl))]
  refine dprim_congr ?_ hs.2 ht.2
  filter_upwards [Lp.coeFn_add (X u) (Y (P u)), hX u, hY (P u), hP u] with p h1 h2 h3 h4
  change (X u + Y (P u) : Lp ℝ 2 _) p = _
  rw [h1, Pi.add_apply, h2, h3, h4]

theorem dprim_coe_sub {S T : ℝ} (u v : Lp ℝ 2 (volume.restrict (box S T))) {p : ℝ × ℝ} (h1 : p.1 ≤ S) (h2 : p.2 ≤ T) :
    dprim (u - v : Lp ℝ 2 (volume.restrict (box S T))) p = dprim u p - dprim v p := by
  rw [← dprim_sub ((Lp.memLp u).integrable one_le_two) ((Lp.memLp v).integrable one_le_two) h1 h2]
  exact dprim_congr (Lp.coeFn_sub u v) h1 h2

/-- The operator `h ↦ (θ I h)_{st}` for the weight `θ = α(s) - φ(s) ψ(t)`. -/
theorem exists_weight_op {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) {α φ ψ : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hφ : ContDiff ℝ 1 φ)
    (hψ : ContDiff ℝ 1 ψ) : ∃ K : Lp ℝ 2 (volume.restrict (box S T)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S T)),
      ∀ u : Lp ℝ 2 (volume.restrict (box S T)), ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
        dprim (K u) (s, t) = (α s - φ s * ψ t) * dprim u (s, t) := by
  obtain ⟨X, hX⟩ := exists_weight_fst (T := T) hS hα
  obtain ⟨Y, hY⟩ := exists_weight_fst (T := T) hS hφ
  obtain ⟨Z, hZ⟩ := exists_weight_snd S hT hψ
  refine ⟨X - Z ∘L Y, fun u s hs t ht => ?_⟩
  change dprim (X u - Z (Y u) : Lp ℝ 2 _) (s, t) = _
  rw [dprim_coe_sub _ _ hs.2 ht.2, hX u s hs t ht, hZ _ s hs t ht, hY u s hs t ht]; ring

/-- The operator that makes the double primitive zero on the wall `t = T`. -/
theorem exists_wall_op (S : ℝ) {T : ℝ} (hT : 0 < T) : ∃ P : Lp ℝ 2 (volume.restrict (box S T)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S T)),
    ∀ u : Lp ℝ 2 (volume.restrict (box S T)), ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T,
      dprim (P u) (s, t) = dprim u (s, t) - t / T * dprim u (s, T) := by
  obtain ⟨R, hR⟩ := exists_tprim_op S hT.le (c := fun _ => T) measurable_const fun _ _ => le_rfl
  refine ⟨ContinuousLinearMap.id ℝ _ - T⁻¹ • R, fun u s hs t ht => ?_⟩
  change dprim (u - T⁻¹ • R u : Lp ℝ 2 _) (s, t) = _
  have h1 : dprim (T⁻¹ • R u : Lp ℝ 2 (volume.restrict (box S T))) (s, t) = T⁻¹ * (t * dprim u (s, T)) := by
    rw [← dprim_row hT.le (Lp.memLp u) hs.2 ht, ← dprim_const_mul]
    refine dprim_congr ?_ hs.2 ht.2
    filter_upwards [Lp.coeFn_smul T⁻¹ (R u), hR u] with p h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  rw [dprim_coe_sub _ _ hs.2 ht.2, h1]; ring

end HalfStrip.Corner
