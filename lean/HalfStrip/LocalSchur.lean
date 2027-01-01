/-
Schur's test for the double primitive, in the form of a weighted Cauchy-Schwarz inequality followed by a change of the order of
integration. General weights; nothing here depends on the parameters of the strip.
-/
import HalfStrip.LocalInt

namespace HalfStrip.Corner

open MeasureTheory Set
open scoped ENNReal

/-- Cauchy-Schwarz with a weight. -/
theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {f w : α → ℝ≥0∞} (hf : AEMeasurable f ν) (hw : AEMeasurable w ν)
    (h0 : ∀ᵐ x ∂ν, w x ≠ 0 ∧ w x ≠ ⊤) : (∫⁻ x, f x ∂ν) ^ 2 ≤ (∫⁻ x, w x ∂ν) * ∫⁻ x, f x ^ 2 / w x ∂ν := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two (f := fun x => w x ^ (1 / 2 : ℝ))
    (g := fun x => f x * w x ^ (-(1 / 2) : ℝ)) (hw.pow_const _) (hf.mul (hw.pow_const _))
  have e1 : ∫⁻ x, ((fun x => w x ^ (1 / 2 : ℝ)) * fun x => f x * w x ^ (-(1 / 2) : ℝ)) x ∂ν = ∫⁻ x, f x ∂ν := by
    refine lintegral_congr_ae (h0.mono fun x hx => ?_)
    simp only [Pi.mul_apply]
    rw [mul_left_comm, ← ENNReal.rpow_add _ _ hx.1 hx.2]
    simp
  have e2 : ∀ x, (w x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w x := fun x => by rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ x, (f x * w x ^ (-(1 / 2) : ℝ)) ^ (2 : ℝ) = f x ^ 2 / w x := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ENNReal.rpow_two,
      show (-(1 / 2) : ℝ) * 2 = -1 by norm_num, ENNReal.rpow_neg_one, div_eq_mul_inv]
  simp only [e1, e2, e3] at h1
  calc (∫⁻ x, f x ∂ν) ^ 2 ≤ ((∫⁻ x, w x ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, f x ^ 2 / w x ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [← ENNReal.rpow_two, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

theorem measurableSet_box_past {q : ℝ × ℝ} : MeasurableSet {p : ℝ × ℝ | q ∈ box p.1 p.2} :=
  measurableSet_past.preimage (measurable_id.prodMk measurable_const)

/-- Schur's test for the double primitive with a weight `w`, an upper bound `W` of its double primitive and a multiplier `A`. -/
theorem schur_past {S T : ℝ} {A w W : ℝ × ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hA : Measurable A) (hw : Measurable w) (hW : Measurable W)
    (h0 : ∀ q ∈ box S T, w q ≠ 0 ∧ w q ≠ ⊤) (h1 : ∀ p ∈ box S T, ∫⁻ q in box p.1 p.2, w q ≤ W p)
    (h2 : ∀ q ∈ box S T, ∫⁻ p in box S T, {p : ℝ × ℝ | q ∈ box p.1 p.2}.indicator (fun p => A p * W p) p ≤ C * w q)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (box S T))) :
    ∫⁻ p in box S T, A p * (∫⁻ q in box p.1 p.2, f q) ^ 2 ≤ C * ∫⁻ q in box S T, f q ^ 2 := by
  set μ := volume.restrict (box S T) with hμ
  set k : ℝ × ℝ → ℝ × ℝ → ℝ≥0∞ := fun p q =>
    {x : (ℝ × ℝ) × (ℝ × ℝ) | x.2 ∈ box x.1.1 x.1.2}.indicator (fun x => A x.1 * W x.1 * (f x.2 ^ 2 / w x.2)) (p, q) with hk
  have hkm : AEMeasurable (Function.uncurry k) (μ.prod μ) := by
    refine AEMeasurable.indicator ?_ measurableSet_past
    exact ((hA.comp measurable_fst).mul (hW.comp measurable_fst)).aemeasurable.mul
      (((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).pow_const 2).div (hw.comp measurable_snd).aemeasurable)
  have hAW : Measurable fun p => A p * W p := hA.mul hW
  have hfg : AEMeasurable (fun q => f q ^ 2 / w q) μ := (hf.pow_const 2).div hw.aemeasurable
  calc ∫⁻ p, A p * (∫⁻ q in box p.1 p.2, f q) ^ 2 ∂μ ≤ ∫⁻ p, ∫⁻ q, k p q ∂μ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (measurableSet_box S T)] with p hp
        have hr : μ.restrict (box p.1 p.2) = volume.restrict (box p.1 p.2) := by
          rw [hμ, Measure.restrict_restrict (measurableSet_box _ _), inter_eq_self_of_subset_left (box_subset hp)]
        have h3 := sq_lintegral_le (ν := volume.restrict (box p.1 p.2)) (f := f) (w := w)
          (hf.mono_measure (Measure.restrict_mono (box_subset hp) le_rfl)) hw.aemeasurable
          ((ae_restrict_mem (measurableSet_box _ _)).mono fun q hq => h0 q (box_subset hp hq))
        have h4 : ∫⁻ q, k p q ∂μ = A p * W p * ∫⁻ q in box p.1 p.2, f q ^ 2 / w q := by
          have : ∀ q, k p q = (box p.1 p.2).indicator (fun q => A p * W p * (f q ^ 2 / w q)) q := fun q => rfl
          simp_rw [this]
          rw [lintegral_indicator (measurableSet_box _ _), hr, lintegral_const_mul'' _ (hfg.mono_measure ?_)]
          exact Measure.restrict_mono (box_subset hp) le_rfl
        rw [h4, mul_assoc]
        gcongr
        exact h3.trans (by gcongr; exact h1 p hp)
    _ = ∫⁻ q, ∫⁻ p, k p q ∂μ ∂μ := lintegral_lintegral_swap hkm
    _ ≤ ∫⁻ q, C * f q ^ 2 ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (measurableSet_box S T)] with q hq
        have : ∀ p, k p q = {p : ℝ × ℝ | q ∈ box p.1 p.2}.indicator (fun p => A p * W p) p * (f q ^ 2 / w q) := fun p => by
          by_cases h : q ∈ box p.1 p.2
          · rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | q ∈ box p.1 p.2} from h)]
            exact indicator_of_mem (s := {x : (ℝ × ℝ) × (ℝ × ℝ) | x.2 ∈ box x.1.1 x.1.2}) h _
          · rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | q ∈ box p.1 p.2} from h), zero_mul]
            exact indicator_of_notMem (s := {x : (ℝ × ℝ) × (ℝ × ℝ) | x.2 ∈ box x.1.1 x.1.2}) h _
        simp_rw [this]
        rw [lintegral_mul_const _ (hAW.indicator measurableSet_box_past)]
        calc _ ≤ C * w q * (f q ^ 2 / w q) := by gcongr; exact h2 q hq
          _ = C * f q ^ 2 := by rw [mul_assoc, ENNReal.mul_div_cancel (h0 q hq).1 (h0 q hq).2]
    _ = _ := lintegral_const_mul'' _ (hf.pow_const 2)

/-- The double primitive of a real function is bounded by the one of its absolute value. -/
theorem ofReal_abs_dprim_le (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ENNReal.ofReal |dprim h p| ≤ ∫⁻ q in box p.1 p.2, ENNReal.ofReal |h q| := by
  have := enorm_integral_le_lintegral_enorm (μ := volume.restrict (box p.1 p.2)) h
  simp only [Real.enorm_eq_ofReal_abs] at this
  exact this

end HalfStrip.Corner
