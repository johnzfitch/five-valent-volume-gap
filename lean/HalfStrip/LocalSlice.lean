/-
The single primitive `(s, t) ↦ ∫₀ˢ h(x, t) dx` on boxes: measurability, the `L²` bound, and the product rule
`I(χ h + χ' ∫₀ˢ h) = χ I h` for a cutoff `χ(s)`. Nothing here depends on the parameters of the strip.
-/
import HalfStrip.LocalOp
import HalfStrip.LocalSchur

namespace HalfStrip.Corner

open MeasureTheory Set
open scoped ENNReal

/-- The primitive in the first variable. -/
noncomputable def sprim (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ x in Ioc 0 p.1, h (x, p.2)

theorem restrict_box_eq (S T : ℝ) : volume.restrict (box S T) = (volume.restrict (Ioc 0 S)).prod (volume.restrict (Ioc 0 T)) := by
  rw [Measure.prod_restrict]; rfl

theorem ae_snd {S T : ℝ} {P : ℝ → Prop} (h : ∀ᵐ y ∂volume.restrict (Ioc 0 T), P y) : ∀ᵐ p ∂volume.restrict (box S T), P p.2 := by
  rw [restrict_box_eq]; exact Measure.quasiMeasurePreserving_snd.ae h

theorem slice_integrable {S T : ℝ} {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box S T)) :
    ∀ᵐ y ∂volume.restrict (Ioc 0 T), IntegrableOn (fun x => h (x, y)) (Ioc 0 S) := by
  rw [IntegrableOn, restrict_box_eq] at hh; exact hh.prod_left_ae

theorem slice_congr {S T : ℝ} {h h' : ℝ × ℝ → ℝ} (hh : h =ᵐ[volume.restrict (box S T)] h') :
    ∀ᵐ y ∂volume.restrict (Ioc 0 T), ∀ᵐ x ∂volume.restrict (Ioc 0 S), h (x, y) = h' (x, y) := by
  rw [restrict_box_eq] at hh
  exact Measure.ae_ae_of_ae_prod (p := fun z : ℝ × ℝ => h z.swap = h' z.swap) (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh)

theorem sprim_congr {S T : ℝ} {h h' : ℝ × ℝ → ℝ} (hh : h =ᵐ[volume.restrict (box S T)] h') :
    sprim h =ᵐ[volume.restrict (box S T)] sprim h' := by
  filter_upwards [ae_snd (S := S) (slice_congr hh), ae_restrict_mem (measurableSet_box S T)] with p h1 h2
  exact integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right h2.1.2) le_rfl) h1)

theorem sprim_add {S T : ℝ} {h h' : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box S T)) (hh' : IntegrableOn h' (box S T)) :
    sprim (fun p => h p + h' p) =ᵐ[volume.restrict (box S T)] fun p => sprim h p + sprim h' p := by
  filter_upwards [ae_snd (S := S) (slice_integrable hh), ae_snd (S := S) (slice_integrable hh'), ae_restrict_mem (measurableSet_box S T)]
    with p h1 h2 h3
  exact integral_add (h1.mono_set (Ioc_subset_Ioc_right h3.1.2)) (h2.mono_set (Ioc_subset_Ioc_right h3.1.2))

theorem sprim_const_mul (a : ℝ) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : sprim (fun q => a * h q) p = a * sprim h p := integral_const_mul _ _

theorem aestronglyMeasurable_sprim {S T : ℝ} {h : ℝ × ℝ → ℝ} (hh : AEStronglyMeasurable h (volume.restrict (box S T))) :
    AEStronglyMeasurable (sprim h) (volume.restrict (box S T)) := by
  have hq : QuasiMeasurePreserving (fun x : (ℝ × ℝ) × ℝ => (x.2, x.1.2))
      ((volume.restrict (box S T)).prod (volume.restrict (Ioc 0 S))) (volume.restrict (box S T)) := by
    rw [restrict_box_eq]
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_snd.prodMap (QuasiMeasurePreserving.id _))
  have hm : MeasurableSet {x : (ℝ × ℝ) × ℝ | x.2 ∈ Ioc 0 x.1.1} :=
    (measurableSet_lt (f := fun _ : (ℝ × ℝ) × ℝ => (0 : ℝ)) (g := fun x => x.2) (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (f := fun x : (ℝ × ℝ) × ℝ => x.2) (g := fun x => x.1.1) (by fun_prop) (by fun_prop))
  have h1 := ((hh.comp_quasiMeasurePreserving hq).indicator hm).integral_prod_right'
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_box S T)] with p hp
  have : ∀ x, {x : (ℝ × ℝ) × ℝ | x.2 ∈ Ioc 0 x.1.1}.indicator (h ∘ fun x : (ℝ × ℝ) × ℝ => (x.2, x.1.2)) (p, x) =
      (Ioc 0 p.1).indicator (fun x => h (x, p.2)) x := fun x => rfl
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hp.1.2), sprim]

theorem lintegral_sprim_le {S T : ℝ} (hS : 0 ≤ S) {h : ℝ × ℝ → ℝ} (hh : AEStronglyMeasurable h (volume.restrict (box S T))) :
    ∫⁻ p in box S T, ENNReal.ofReal (sprim h p ^ 2) ≤ ENNReal.ofReal (S ^ 2) * ∫⁻ p in box S T, ENNReal.ofReal (h p ^ 2) := by
  have hm : AEMeasurable (fun p => ENNReal.ofReal (h p ^ 2)) ((volume.restrict (Ioc 0 S)).prod (volume.restrict (Ioc 0 T))) := by
    rw [← restrict_box_eq]; have := hh.aemeasurable; fun_prop
  have hsl : ∀ᵐ y ∂volume.restrict (Ioc 0 T), AEStronglyMeasurable (fun x => h (x, y)) (volume.restrict (Ioc 0 S)) := by
    have := hh; rw [restrict_box_eq] at this
    exact this.prod_swap.prodMk_left
  have h1 : ∀ᵐ p ∂volume.restrict (box S T), ENNReal.ofReal (sprim h p ^ 2) ≤
      ENNReal.ofReal S * ∫⁻ x in Ioc 0 S, ENNReal.ofReal (h (x, p.2) ^ 2) := by
    filter_upwards [ae_snd (S := S) hsl, ae_restrict_mem (measurableSet_box S T)] with p h1 hp
    have h2 : ENNReal.ofReal |sprim h p| ≤ ∫⁻ x in Ioc 0 S, ENNReal.ofReal |h (x, p.2)| := by
      have := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc 0 p.1)) fun x => h (x, p.2)
      simp only [Real.enorm_eq_ofReal_abs] at this
      exact this.trans (lintegral_mono_set (Ioc_subset_Ioc_right hp.1.2))
    have h3 := sq_lintegral_le (ν := volume.restrict (Ioc 0 S)) (f := fun x => ENNReal.ofReal |h (x, p.2)|) (w := fun _ => 1)
      (continuous_abs.comp_aestronglyMeasurable h1).aemeasurable.ennreal_ofReal (by fun_prop) (by simp)
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
    refine (pow_le_pow_left' h2 2).trans (h3.trans_eq ?_)
    rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    simp only [div_one, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  refine (lintegral_mono_ae h1).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, restrict_box_eq, lintegral_prod_symm _ hm]
  have h2 := lintegral_prod_mul (μ := volume.restrict (Ioc 0 S)) (ν := volume.restrict (Ioc 0 T)) (f := fun _ => 1)
    (g := fun y => ∫⁻ x in Ioc 0 S, ENNReal.ofReal (h (x, y) ^ 2)) (by fun_prop) hm.lintegral_prod_left'
  simp only [one_mul] at h2
  rw [h2, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ← mul_assoc, ← ENNReal.ofReal_mul hS, sq]

theorem lintegral_dprim_le {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) {h : ℝ × ℝ → ℝ} (hh : AEStronglyMeasurable h (volume.restrict (box S T))) :
    ∫⁻ p in box S T, ENNReal.ofReal (dprim h p ^ 2) ≤ ENNReal.ofReal ((S * T) ^ 2) * ∫⁻ p in box S T, ENNReal.ofReal (h p ^ 2) := by
  have hv : volume (box S T) = ENNReal.ofReal (S * T) := by
    rw [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, sub_zero, sub_zero, ENNReal.ofReal_mul hS]
  have h1 : ∀ p ∈ box S T, ENNReal.ofReal (dprim h p ^ 2) ≤ ENNReal.ofReal (S * T) * ∫⁻ q in box S T, ENNReal.ofReal (h q ^ 2) := by
    intro p hp
    have h2 := (ofReal_abs_dprim_le h p).trans (lintegral_mono_set (box_subset hp))
    have h3 := sq_lintegral_le (ν := volume.restrict (box S T)) (f := fun q => ENNReal.ofReal |h q|) (w := fun _ => 1)
      (by have := hh.aemeasurable; fun_prop) (by fun_prop) (by simp)
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
    refine (pow_le_pow_left' h2 2).trans (h3.trans_eq ?_)
    rw [lintegral_one, Measure.restrict_apply_univ, hv]
    simp only [div_one, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  refine (setLIntegral_mono' (measurableSet_box _ _) h1).trans_eq ?_
  rw [setLIntegral_const, hv, mul_right_comm, ← ENNReal.ofReal_mul (by positivity), sq]

/-- The product rule on an interval. -/
theorem integral_cutoff {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {s : ℝ} {u : ℝ → ℝ} (hu : IntegrableOn u (Ioc 0 s)) :
    ∫ x in Ioc 0 s, (χ x * u x + deriv χ x * ∫ y in Ioc 0 x, u y) = χ s * ∫ x in Ioc 0 s, u x := by
  rcases lt_or_ge s 0 with hs | hs
  · simp [Ioc_eq_empty_of_le hs.le]
  set μ := volume.restrict (Ioc 0 s) with hμ
  have hmem : ∀ᵐ x ∂μ, x ∈ Ioc 0 s := ae_restrict_mem measurableSet_Ioc
  have hd : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hdi : Integrable (deriv χ) μ := hd.integrableOn_Ioc
  have hχu : Integrable (fun x => χ x * u x) μ := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := s)).exists_bound_of_continuousOn hχ.continuous.continuousOn
    exact hu.bdd_mul (c := C) hχ.continuous.aestronglyMeasurable (hmem.mono fun x hx => hC x (Ioc_subset_Icc_self hx))
  set K : ℝ → ℝ → ℝ := fun x y => {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z => deriv χ z.1 * u z.2) (x, y) with hK
  have hKi : Integrable (Function.uncurry K) (μ.prod μ) :=
    (hdi.mul_prod hu).indicator (measurableSet_le (f := fun z : ℝ × ℝ => z.2) (g := fun z => z.1) (by fun_prop) (by fun_prop))
  have h1 : ∀ x ∈ Ioc 0 s, ∫ y, K x y ∂μ = deriv χ x * ∫ y in Ioc 0 x, u y := fun x hx => by
    have : ∀ y, K x y = (Iic x).indicator (fun y => deriv χ x * u y) y := fun y => rfl
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hx.2, integral_const_mul]
  have h2 : ∀ y ∈ Ioc 0 s, ∫ x, K x y ∂μ = χ s * u y - χ y * u y := fun y hy => by
    have : ∀ x, K x y = (Ici y).indicator (fun x => deriv χ x * u y) x := fun x => rfl
    simp_rw [this]
    have e : Ioc 0 s ∩ Ici y = Icc y s := by ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]; have := hy.1; grind
    rw [setIntegral_indicator measurableSet_Ici, e, integral_mul_const, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_deriv_eq_sub
        (fun x _ => hχ.differentiable one_ne_zero x) (hd.intervalIntegrable _ _), sub_mul]
  have h3 : ∫ x, (deriv χ x * ∫ y in Ioc 0 x, u y) ∂μ = χ s * ∫ x, u x ∂μ - ∫ x, χ x * u x ∂μ := by
    rw [← integral_const_mul, ← integral_sub (hu.const_mul _) hχu, ← integral_congr_ae (hmem.mono h2), ← integral_integral_swap hKi]
    exact (integral_congr_ae (hmem.mono h1)).symm
  have h4 : Integrable (fun x => deriv χ x * ∫ y in Ioc 0 x, u y) μ :=
    hKi.integral_prod_left.congr (hmem.mono h1)
  rw [integral_add hχu h4, h3]; ring

/-- A continuous function of the first variable is bounded on a box. -/
theorem exists_bound_fst {f : ℝ → ℝ} (hf : Continuous f) (S T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ p ∈ box S T, |f p.1| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := S)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨|C|, abs_nonneg _, fun p hp => (hC p.1 (Ioc_subset_Icc_self hp.1)).trans (le_abs_self _)⟩

theorem memLp_fst_mul {f : ℝ → ℝ} (hf : Continuous f) {S T : ℝ} {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (box S T))) :
    MemLp (fun p => f p.1 * h p) 2 (volume.restrict (box S T)) := by
  obtain ⟨C, -, hC⟩ := exists_bound_fst hf S T
  exact memLp_two_of_bound hh (hf.comp continuous_fst).aestronglyMeasurable ((ae_restrict_mem (measurableSet_box S T)).mono hC)

theorem memLp_sprim {S T : ℝ} (hS : 0 ≤ S) {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (box S T))) :
    MemLp (sprim h) 2 (volume.restrict (box S T)) :=
  memLp_two_of_le hS (aestronglyMeasurable_sprim hh.aestronglyMeasurable) hh (lintegral_sprim_le hS hh.aestronglyMeasurable)

/-- The product rule for the double primitive and a cutoff in the first variable. -/
theorem dprim_cutoff {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {s t : ℝ} (hs : 0 ≤ s) {h : ℝ × ℝ → ℝ}
    (hh : MemLp h 2 (volume.restrict (box s t))) :
    dprim (fun q => χ q.1 * h q + deriv χ q.1 * sprim h q) (s, t) = χ s * dprim h (s, t) := by
  have hhi : Integrable h (volume.restrict (box s t)) := hh.integrable one_le_two
  have h1 : Integrable (fun q => χ q.1 * h q + deriv χ q.1 * sprim h q) (volume.restrict (box s t)) :=
    ((memLp_fst_mul hχ.continuous hh).add (memLp_fst_mul (hχ.continuous_deriv le_rfl) (memLp_sprim hs hh))).integrable one_le_two
  have hsl := slice_integrable hhi
  rw [restrict_box_eq] at h1 hhi
  simp only [dprim]
  rw [restrict_box_eq, integral_prod_symm _ h1, integral_prod_symm _ hhi, ← integral_const_mul]
  refine integral_congr_ae (hsl.mono fun y hy => ?_)
  exact integral_cutoff hχ hy

end HalfStrip.Corner
