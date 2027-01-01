/-
Bounded operators between `L²` spaces from maps of functions, square integrability from a bound with lower integrals, and boxes compared
with the strip.
-/
import HalfStrip.LocalInt

namespace HalfStrip.Corner

open MeasureTheory Set
open scoped ENNReal

section General

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

theorem eLpNorm_two_sq {f : α → ℝ} (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  rw [← ENNReal.rpow_two, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) hf, ← ENNReal.rpow_mul]
  simp only [ENNReal.toReal_ofNat, one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel₀, ENNReal.rpow_one,
    ENNReal.rpow_two]
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem eLpNorm_two_le {f : β → ℝ} {g : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : AEStronglyMeasurable f ν) (hg : MemLp g 2 μ)
    (h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν ≤ ENNReal.ofReal (C ^ 2) * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) :
    eLpNorm f 2 ν ≤ ENNReal.ofReal C * eLpNorm g 2 μ := by
  rw [← eLpNorm_two_sq hf, ← eLpNorm_two_sq hg.aestronglyMeasurable, ENNReal.ofReal_pow hC, ← mul_pow] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

theorem memLp_two_of_le {f : β → ℝ} {g : α → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : AEStronglyMeasurable f ν) (hg : MemLp g 2 μ)
    (h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν ≤ ENNReal.ofReal (C ^ 2) * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) : MemLp f 2 ν :=
  (eLpNorm_two_le hC hf hg h).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

/-- A linear map of functions with a bound in `L²` is a bounded operator. -/
theorem exists_clm (Φ : (α → ℝ) → β → ℝ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ h, MemLp h 2 μ → AEStronglyMeasurable (Φ h) ν)
    (hadd : ∀ h h', MemLp h 2 μ → MemLp h' 2 μ → Φ (fun x => h x + h' x) =ᵐ[ν] fun x => Φ h x + Φ h' x)
    (hsmul : ∀ (a : ℝ) h, MemLp h 2 μ → Φ (fun x => a * h x) =ᵐ[ν] fun x => a * Φ h x)
    (hcongr : ∀ h h', h =ᵐ[μ] h' → Φ h =ᵐ[ν] Φ h')
    (hb : ∀ h, MemLp h 2 μ → ∫⁻ x, ENNReal.ofReal (Φ h x ^ 2) ∂ν ≤ ENNReal.ofReal (C ^ 2) * ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ) :
    ∃ A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν, (∀ u : Lp ℝ 2 μ, A u =ᵐ[ν] Φ u) ∧ ‖A‖ ≤ C := by
  have hL : ∀ u : Lp ℝ 2 μ, MemLp (Φ u) 2 ν := fun u => memLp_two_of_le hC (hm u (Lp.memLp u)) (Lp.memLp u) (hb u (Lp.memLp u))
  let A₀ : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun := fun u => (hL u).toLp _
      map_add' := fun u v => by
        refine Lp.ext ?_
        filter_upwards [(hL (u + v)).coeFn_toLp, Lp.coeFn_add ((hL u).toLp _) ((hL v).toLp _), (hL u).coeFn_toLp, (hL v).coeFn_toLp,
          hcongr _ _ (Lp.coeFn_add u v), hadd u v (Lp.memLp u) (Lp.memLp v)] with x h1 h2 h3 h4 h5 h6
        rw [h1, h2, h5, Pi.add_apply, h3, h4]
        exact h6
      map_smul' := fun a u => by
        refine Lp.ext ?_
        filter_upwards [(hL (a • u)).coeFn_toLp, Lp.coeFn_smul a ((hL u).toLp _), (hL u).coeFn_toLp,
          hcongr _ _ (Lp.coeFn_smul a u), hsmul a u (Lp.memLp u)] with x h1 h2 h3 h5 h6
        rw [h1, RingHom.id_apply, h2, h5, Pi.smul_apply, h3]
        exact h6 }
  have hbd : ∀ u, ‖A₀ u‖ ≤ C * ‖u‖ := fun u => by
    change ‖(hL u).toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal (r := C) hC, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) ?_
    exact eLpNorm_two_le hC (hm u (Lp.memLp u)) (Lp.memLp u) (hb u (Lp.memLp u))
  exact ⟨A₀.mkContinuous C hbd, fun u => (hL u).coeFn_toLp, A₀.mkContinuous_norm_le hC hbd⟩

theorem memLp_two_of_bound {f g : α → ℝ} {C : ℝ} (hf : MemLp f 2 μ) (hg : AEStronglyMeasurable g μ) (hb : ∀ᵐ x ∂μ, |g x| ≤ C) :
    MemLp (fun x => g x * f x) 2 μ := by
  refine MemLp.of_le_mul (c := C) hf (hg.mul hf.aestronglyMeasurable) (hb.mono fun x hx => ?_)
  rw [norm_mul, Real.norm_eq_abs]; gcongr

end General

theorem box_ae_eq (S T : ℝ) : (Ioo 0 S ×ˢ Ioo 0 T : Set (ℝ × ℝ)) =ᵐ[volume] box S T := by
  rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc

theorem restrict_box (S T : ℝ) : volume.restrict (Ioo 0 S ×ˢ Ioo 0 T : Set (ℝ × ℝ)) = volume.restrict (box S T) :=
  Measure.restrict_congr_set (box_ae_eq S T)

theorem restrict_box_le (S : ℝ) : volume.restrict (box S Real.pi) ≤ volume.restrict strip := by
  rw [← restrict_box]; exact Measure.restrict_mono (prod_mono Ioo_subset_Ioi_self le_rfl) le_rfl

theorem box_subset_closedStrip (S : ℝ) : box S Real.pi ⊆ closedStrip := fun _ hp => ⟨hp.1.1.le, hp.2.1.le, hp.2.2⟩

theorem measurableSet_strip : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo

theorem measurableSet_closedStrip : MeasurableSet closedStrip := measurableSet_Ici.prod measurableSet_Icc

theorem strip_subset_closedStrip : strip ⊆ closedStrip := fun _ hp => ⟨(show (0 : ℝ) < _ from hp.1).le, hp.2.1.le, hp.2.2.le⟩

/-- A continuous function on the closed strip is bounded on bounded parts. -/
theorem exists_bound {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F closedStrip) (S : ℝ) : ∃ M, 0 ≤ M ∧ ∀ p ∈ box S Real.pi, |F p| ≤ M := by
  have hK : IsCompact (Icc 0 S ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.mono (prod_mono Icc_subset_Ici_self le_rfl))
  exact ⟨|M|, abs_nonneg _, fun p hp => (hM p ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2.1.le, hp.2.2⟩).trans (le_abs_self _)⟩

theorem ContinuousOn.aesm_box {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F closedStrip) (S : ℝ) :
    AEStronglyMeasurable F (volume.restrict (box S Real.pi)) :=
  (hF.mono (box_subset_closedStrip S)).aestronglyMeasurable (measurableSet_box _ _)

@[fun_prop]
theorem measurable_potential (m n lam c : ℝ) : Measurable (potential m n lam c) := by
  unfold potential
  have h1 : Measurable Real.sinh := Real.continuous_sinh.measurable
  have h2 : Measurable Real.cosh := Real.continuous_cosh.measurable
  fun_prop

end HalfStrip.Corner
