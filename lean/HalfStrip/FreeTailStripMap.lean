/-
The variables `U = c cosh s`, `v = -c cos t`: the map, its inverse, and the change of variables in integrals. For Section 3 of
`HalfStrip/FREETAIL.md`.
-/
import HalfStrip.Tail
import HalfStrip.RegularCut

namespace HalfStrip.FreeTail.Strip

open MeasureTheory Set Filter Topology Corner HalfStrip.Tail
open scoped ENNReal

/-- `(s, t) ↦ (c cosh s, -c cos t)`. -/
noncomputable def Phi (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (c * Real.cosh p.1, -(c * Real.cos p.2))

/-- The inverse of `Phi`, continued to a continuous map of the plane into the closed strip. -/
noncomputable def Psi (c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (Real.arcosh (max (q.1 / c) 1), Real.arccos (-(q.2 / c)))

/-- The image of the strip. -/
def far (c : ℝ) : Set (ℝ × ℝ) := Ioi c ×ˢ Ioo (-c) c

/-- The Jacobian of `Phi`. -/
noncomputable def jac (c : ℝ) (p : ℝ × ℝ) : ℝ := c ^ 2 * (Real.sinh p.1 * Real.sin p.2)

variable {c : ℝ}

theorem continuous_Phi (c : ℝ) : Continuous (Phi c) := by unfold Phi; fun_prop

theorem measurable_Phi (c : ℝ) : Measurable (Phi c) := (continuous_Phi c).measurable

theorem continuous_Psi (c : ℝ) : Continuous (Psi c) := by
  refine Continuous.prodMk ?_ (Real.continuous_arccos.comp (by fun_prop))
  exact Real.continuousOn_arcosh.comp_continuous (by fun_prop) fun q => mem_Ici.2 (le_max_right _ _)

theorem measurable_Psi (c : ℝ) : Measurable (Psi c) := (continuous_Psi c).measurable

theorem continuous_jac (c : ℝ) : Continuous (jac c) := by
  unfold jac; exact continuous_const.mul ((Real.continuous_sinh.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd))

theorem measurable_jac (c : ℝ) : Measurable (jac c) := (continuous_jac c).measurable

theorem Psi_mem (c : ℝ) (q : ℝ × ℝ) : Psi c q ∈ closedStrip :=
  ⟨Real.arcosh_nonneg (le_max_right _ _), Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem jac_pos (hc : 0 < c) {p : ℝ × ℝ} (hp : p ∈ strip) : 0 < jac c p :=
  mul_pos (pow_pos hc 2) (mul_pos (Real.sinh_pos_iff.2 hp.1) (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2))

theorem Psi_Phi (hc : 0 < c) {p : ℝ × ℝ} (hp : p ∈ closedStrip) : Psi c (Phi c p) = p := by
  have h1 : c * Real.cosh p.1 / c = Real.cosh p.1 := by field_simp
  have h2 : -(-(c * Real.cos p.2) / c) = Real.cos p.2 := by field_simp
  refine Prod.ext ?_ ?_
  · simp only [Psi, Phi]
    rw [h1, max_eq_left (Real.one_le_cosh _), Real.arcosh_cosh hp.1]
  · simp only [Psi, Phi]
    rw [h2, Real.arccos_cos hp.2.1 hp.2.2]

theorem Phi_Psi (hc : 0 < c) {q : ℝ × ℝ} (h1 : c ≤ q.1) (h2 : q.2 ∈ Icc (-c) c) : Phi c (Psi c q) = q := by
  have h3 : 1 ≤ q.1 / c := (one_le_div hc).2 h1
  have h4 : q.2 / c ≤ 1 := (div_le_one hc).2 h2.2
  have h5 : -1 ≤ q.2 / c := by rw [le_div_iff₀ hc]; linarith [h2.1]
  refine Prod.ext ?_ ?_
  · simp only [Psi, Phi]
    rw [max_eq_left h3, Real.cosh_arcosh h3]; field_simp
  · simp only [Psi, Phi]
    rw [Real.cos_arccos (by linarith) (by linarith)]; field_simp

theorem Phi_mem (hc : 0 < c) {p : ℝ × ℝ} (hp : p ∈ strip) : Phi c p ∈ far c := by
  have h1 : 1 < Real.cosh p.1 := Real.one_lt_cosh.2 (ne_of_gt hp.1)
  have h2 : Real.cos p.2 < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hp.2.2.le hp.2.1
  have h3 : -1 < Real.cos p.2 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi hp.2.1.le le_rfl hp.2.2
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Phi, mem_Ioi] <;> nlinarith

theorem Phi_mem_band {p : ℝ × ℝ} (hc : 0 < c) : (Phi c p).2 ∈ Icc (-c) c := by
  have h1 := Real.cos_le_one p.2
  have h2 := Real.neg_one_le_cos p.2
  constructor <;> simp only [Phi] <;> nlinarith

theorem Psi_mem_strip (hc : 0 < c) {q : ℝ × ℝ} (hq : q ∈ far c) : Psi c q ∈ strip := by
  have h3 : 1 < q.1 / c := (one_lt_div hc).2 hq.1
  have h4 : q.2 / c < 1 := (div_lt_one hc).2 hq.2.2
  have h5 : -1 < q.2 / c := by rw [lt_div_iff₀ hc]; linarith [hq.2.1]
  refine ⟨Real.arcosh_pos (lt_max_of_lt_left h3), Real.arccos_pos.2 (by linarith), ?_⟩
  refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_
  have := Real.arccos_eq_pi.1 h
  linarith

theorem image_Phi (hc : 0 < c) (S : Set (ℝ × ℝ)) : Phi c '' (strip ∩ Phi c ⁻¹' S) = far c ∩ S := by
  ext q; constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨Phi_mem hc hp.1, hp.2⟩
  · intro hq
    have h := Phi_Psi hc hq.1.1.le ⟨hq.1.2.1.le, hq.1.2.2.le⟩
    exact ⟨Psi c q, ⟨Psi_mem_strip hc hq.1, by rw [mem_preimage, h]; exact hq.2⟩, h⟩

theorem injOn_Phi (hc : 0 < c) : InjOn (Phi c) strip := fun p hp p' hp' h => by
  rw [← Psi_Phi hc (strip_subset_closedStrip hp), h, Psi_Phi hc (strip_subset_closedStrip hp')]

/-- The derivative of `Phi`. -/
noncomputable def dPhi (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((c * Real.sinh p.1) • ContinuousLinearMap.id ℝ ℝ).prodMap ((c * Real.sin p.2) • ContinuousLinearMap.id ℝ ℝ)

theorem hasFDerivAt_Phi (c : ℝ) (p : ℝ × ℝ) : HasFDerivAt (Phi c) (dPhi c p) p := by
  have h1 : HasFDerivAt (fun s : ℝ => c * Real.cosh s) ((c * Real.sinh p.1) • ContinuousLinearMap.id ℝ ℝ) p.1 := by
    have := ((Real.hasDerivAt_cosh p.1).const_mul c).hasFDerivAt
    refine this.congr_fderiv ?_
    ext; simp
  have h2 : HasFDerivAt (fun t : ℝ => -(c * Real.cos t)) ((c * Real.sin p.2) • ContinuousLinearMap.id ℝ ℝ) p.2 := by
    have := ((Real.hasDerivAt_cos p.2).const_mul c).neg.hasFDerivAt
    refine this.congr_fderiv ?_
    ext; simp
  exact HasFDerivAt.prodMap p h1 h2

theorem det_dPhi (c : ℝ) (p : ℝ × ℝ) : (dPhi c p).det = jac c p := by
  have : ((dPhi c p : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      ((c * Real.sinh p.1) • LinearMap.id (R := ℝ) (M := ℝ)).prodMap ((c * Real.sin p.2) • LinearMap.id (R := ℝ) (M := ℝ)) := by
    ext <;> simp [dPhi]
  rw [ContinuousLinearMap.det, this, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul]
  simp [jac]; ring

theorem measurableSet_far (c : ℝ) : MeasurableSet (far c) := measurableSet_Ioi.prod measurableSet_Ioo

section Change

variable (hc : 0 < c) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
include hc hS

theorem lintegral_far (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ q in far c ∩ S, g q = ∫⁻ p in strip ∩ Phi c ⁻¹' S, ENNReal.ofReal (jac c p) * g (Phi c p) := by
  have hm : MeasurableSet (strip ∩ Phi c ⁻¹' S) := measurableSet_strip.inter (measurable_Phi c hS)
  rw [← image_Phi hc, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm (fun p _ => (hasFDerivAt_Phi c p).hasFDerivWithinAt)
    ((injOn_Phi hc).mono inter_subset_left)]
  exact setLIntegral_congr_fun hm fun p hp => by simp only [det_dPhi, abs_of_pos (jac_pos hc hp.1)]

theorem integral_far (g : ℝ × ℝ → ℝ) : ∫ q in far c ∩ S, g q = ∫ p in strip ∩ Phi c ⁻¹' S, jac c p * g (Phi c p) := by
  have hm : MeasurableSet (strip ∩ Phi c ⁻¹' S) := measurableSet_strip.inter (measurable_Phi c hS)
  rw [← image_Phi hc, integral_image_eq_integral_abs_det_fderiv_smul volume hm (fun p _ => (hasFDerivAt_Phi c p).hasFDerivWithinAt)
    ((injOn_Phi hc).mono inter_subset_left)]
  exact setIntegral_congr_fun hm fun p hp => by simp only [det_dPhi, abs_of_pos (jac_pos hc hp.1), smul_eq_mul]

theorem integrableOn_far (g : ℝ × ℝ → ℝ) :
    IntegrableOn g (far c ∩ S) ↔ IntegrableOn (fun p => jac c p * g (Phi c p)) (strip ∩ Phi c ⁻¹' S) := by
  have hm : MeasurableSet (strip ∩ Phi c ⁻¹' S) := measurableSet_strip.inter (measurable_Phi c hS)
  rw [← image_Phi hc, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
    (fun p _ => (hasFDerivAt_Phi c p).hasFDerivWithinAt) ((injOn_Phi hc).mono inter_subset_left)]
  exact integrableOn_congr_fun (fun p hp => by simp only [det_dPhi, abs_of_pos (jac_pos hc hp.1), smul_eq_mul]) hm

end Change

/-- Null sets of the plane pull back to null sets of the strip. -/
theorem ae_Phi (hc : 0 < c) {P : ℝ × ℝ → Prop} (h : ∀ᵐ q ∂volume.restrict (far c), P q) : ∀ᵐ p ∂mu, P (Phi c p) := by
  classical
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 := lintegral_far hc MeasurableSet.univ (N.indicator 1)
  rw [inter_univ, preimage_univ, inter_univ, lintegral_indicator_one hNm, hN0] at h1
  have h2 := (lintegral_eq_zero_iff (by
    exact (measurable_jac c).ennreal_ofReal.mul ((measurable_one.indicator hNm).comp (measurable_Phi c)))).1 h1.symm
  filter_upwards [h2, ae_mem_strip] with p h3 h4
  by_contra h5
  have h6 : Phi c p ∈ N := hN h5
  simp only [indicator_of_mem h6, Pi.zero_apply, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at h3
  exact absurd h3 (not_le.2 (jac_pos hc h4))

end HalfStrip.FreeTail.Strip
