/-
The left end, part 2: the mean over the angle as a bounded operator `tm` from `L²` of the strip to `L²(0, ∞)`, its adjoint `jm`, `jm h = h(s) / √π`,
which is an isometry.
-/
import PrescribedMean.LeftBasic

namespace PrescribedMean.LeftMean

open MeasureTheory Set HalfStrip HalfStrip.Corner
open scoped ENNReal

theorem strip_prod : (volume : Measure (ℝ × ℝ)).restrict strip = (volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 Real.pi)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; rfl

theorem ae_slices {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂volume.restrict strip, P p) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ t ∂volume.restrict (Ioo 0 Real.pi), P (s, t) := by
  rw [strip_prod] at h; exact Measure.ae_ae_of_ae_prod h

theorem integral_strip {f : ℝ × ℝ → ℝ} (h : IntegrableOn f strip) :
    ∫ p in strip, f p = ∫ s in Ioi (0 : ℝ), ∫ t in Ioo 0 Real.pi, f (s, t) := by
  rw [IntegrableOn, strip_prod] at h; rw [strip_prod, integral_prod _ h]

theorem ofReal_sq (x : ℝ) : ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := by
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]

/-- The Cauchy-Schwarz inequality for a slice; no integrability is needed. -/
theorem slice_cs (f : ℝ → ℝ) (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 Real.pi))) :
    ENNReal.ofReal (((∫ t in Ioo 0 Real.pi, f t) / √Real.pi) ^ 2) ≤ ∫⁻ t in Ioo 0 Real.pi, ENNReal.ofReal (f t ^ 2) := by
  have h1 : ‖∫ t in Ioo 0 Real.pi, f t‖ₑ ^ 2 ≤ ENNReal.ofReal Real.pi * ∫⁻ t in Ioo 0 Real.pi, ENNReal.ofReal (f t ^ 2) := by
    refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_
    refine (sq_lintegral_le (w := fun _ => 1) hf.enorm aemeasurable_const (.of_forall fun x => ⟨one_ne_zero, ENNReal.one_ne_top⟩)).trans (le_of_eq ?_)
    simp [ofReal_sq]
  have h2 : ENNReal.ofReal Real.pi ≠ 0 := by simpa using Real.pi_pos
  rw [div_pow, Real.sq_sqrt Real.pi_pos.le, ENNReal.ofReal_div_of_pos Real.pi_pos, ofReal_sq]
  exact ENNReal.div_le_of_le_mul' h1

theorem exists_tm : ∃ A : H →L[ℝ] Rad (Ioi 0), (∀ Z : H, A Z =ᵐ[volume.restrict (Ioi 0)]
    fun s => (∫ t in Ioo 0 Real.pi, (Z : ℝ × ℝ → ℝ) (s, t)) / √Real.pi) ∧ ‖A‖ ≤ 1 := by
  have key : ∀ {h : ℝ × ℝ → ℝ}, MemLp h 2 (volume.restrict strip) →
      ∀ᵐ s ∂volume.restrict (Ioi 0), IntegrableOn (fun t => h (s, t)) (Ioo 0 Real.pi) := fun {h} hh => by
    have h1 : Integrable (fun p => h p ^ 2) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 Real.pi))) := by
      have := hh.integrable_sq; rwa [strip_prod] at this
    have h2 := hh.aestronglyMeasurable
    rw [strip_prod] at h2
    filter_upwards [h1.prod_right_ae, h2.prodMk_left] with s a1 a2
    exact ((memLp_two_iff_integrable_sq a2).2 a1).integrable one_le_two
  refine exists_clm (fun h s => (∫ t in Ioo 0 Real.pi, h (s, t)) / √Real.pi) zero_le_one (fun h hh => ?_) (fun h h' hh hh' => ?_) (fun a h hh => ?_)
    (fun h h' hh => ?_) fun h hh => ?_
  · have h2 := hh.aestronglyMeasurable
    rw [strip_prod] at h2
    simpa only [div_eq_mul_inv] using (h2.integral_prod_right').mul_const (√Real.pi)⁻¹
  · filter_upwards [key hh, key hh'] with s a1 a2
    rw [integral_add a1 a2, add_div]
  · exact .of_forall fun s => by simp only; rw [integral_const_mul, mul_div_assoc]
  · rw [strip_prod] at hh
    filter_upwards [Measure.ae_ae_of_ae_prod hh] with s a1
    rw [integral_congr_ae a1]
  · have h2 := hh.aestronglyMeasurable
    rw [strip_prod] at h2
    rw [strip_prod, one_pow, ENNReal.ofReal_one, one_mul, lintegral_prod _ (by fun_prop)]
    exact lintegral_mono_ae (by filter_upwards [h2.prodMk_left] with s a2 using slice_cs _ a2)

/-- The mean over the angle. -/
noncomputable def tm : H →L[ℝ] Rad (Ioi 0) := exists_tm.choose

theorem tm_ae (Z : H) : tm Z =ᵐ[volume.restrict (Ioi 0)] fun s => (∫ t in Ioo 0 Real.pi, (Z : ℝ × ℝ → ℝ) (s, t)) / √Real.pi :=
  exists_tm.choose_spec.1 Z

theorem norm_tm : ‖tm‖ ≤ 1 := exists_tm.choose_spec.2

theorem exists_jm : ∃ A : Rad (Ioi 0) →L[ℝ] H, (∀ h : Rad (Ioi 0), A h =ᵐ[volume.restrict strip] fun p => h p.1 / √Real.pi) ∧ ‖A‖ ≤ 1 := by
  have q1 : QuasiMeasurePreserving Prod.fst (volume.restrict strip) (volume.restrict (Ioi (0 : ℝ))) := by
    rw [strip_prod]; exact Measure.quasiMeasurePreserving_fst
  refine exists_clm (ν := volume.restrict strip) (fun h (p : ℝ × ℝ) => h p.1 / √Real.pi) zero_le_one (fun h hh => ?_) (fun h h' hh hh' => ?_) (fun a h hh => ?_) (fun h h' hh => ?_) fun h hh => ?_
  · simpa only [div_eq_mul_inv, Function.comp_def] using (hh.aestronglyMeasurable.comp_quasiMeasurePreserving q1).mul_const (√Real.pi)⁻¹
  · exact .of_forall fun p => add_div _ _ _
  · exact .of_forall fun p => mul_div_assoc _ _ _
  · filter_upwards [q1.ae hh] with p a1
    rw [a1]
  · change ∫⁻ p in strip, _ ≤ _
    rw [strip_prod, one_pow, ENNReal.ofReal_one, one_mul, lintegral_prod _ (by
      have h3 := hh.aestronglyMeasurable.comp_fst (ν := volume.restrict (Ioo 0 Real.pi))
      have h4 := (h3.aemeasurable.div_const (√Real.pi)).pow_const 2
      exact h4.ennreal_ofReal)]
    refine lintegral_mono fun s => ?_
    simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero]
    rw [← ENNReal.ofReal_mul (sq_nonneg _), div_pow, Real.sq_sqrt Real.pi_pos.le, div_mul_cancel₀ _ Real.pi_ne_zero]

/-- The functions that do not depend on the angle. -/
noncomputable def jm : Rad (Ioi 0) →L[ℝ] H := exists_jm.choose

theorem jm_ae (h : Rad (Ioi 0)) : jm h =ᵐ[volume.restrict strip] fun p => h p.1 / √Real.pi := exists_jm.choose_spec.1 h

theorem norm_jm : ‖jm‖ ≤ 1 := exists_jm.choose_spec.2

theorem tm_jm (h : Rad (Ioi 0)) : tm (jm h) = h := by
  refine Lp.ext ?_
  filter_upwards [tm_ae (jm h), ae_slices (jm_ae h)] with s a1 a2
  have h0 : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have h2 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [a1, integral_congr_ae a2, setIntegral_const, Real.volume_real_Ioo_of_le Real.pi_pos.le, sub_zero, smul_eq_mul, div_eq_iff h2]
  nth_rewrite 1 [← h0]
  field_simp

theorem inner_jm (h : Rad (Ioi 0)) (Z : H) : inner ℝ (jm h) Z = inner ℝ h (tm Z) := by
  have h1 : Integrable (fun p => h p.1 / √Real.pi * (Z : ℝ × ℝ → ℝ) p) (volume.restrict strip) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (jm h) Z).congr ?_
    filter_upwards [jm_ae h] with p a1
    rw [a1, real_inner_eq_re_inner, RCLike.inner_apply]; simp [mul_comm]
  have h2 : inner ℝ (jm h) Z = ∫ p in strip, h p.1 / √Real.pi * (Z : ℝ × ℝ → ℝ) p := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [jm_ae h] with p a1
    rw [a1, real_inner_eq_re_inner, RCLike.inner_apply]; simp [mul_comm]
  rw [h2, integral_strip h1, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [tm_ae Z] with s a1
  rw [a1, integral_const_mul, real_inner_eq_re_inner, RCLike.inner_apply]; simp only [conj_trivial, RCLike.re_to_real]; ring

theorem norm_jm_eq (h : Rad (Ioi 0)) : ‖jm h‖ = ‖h‖ := by
  refine le_antisymm ((jm.le_of_opNorm_le norm_jm h).trans (one_mul _).le) ?_
  have := (tm.le_of_opNorm_le norm_tm (jm h))
  rwa [tm_jm, one_mul] at this

end PrescribedMean.LeftMean
