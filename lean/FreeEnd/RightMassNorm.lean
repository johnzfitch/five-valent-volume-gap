/-
The mass at the right end, part 5: the comparison of the norms under the substitution `cosh s' = c² cosh s`.
-/
import FreeEnd.RightMassMove

namespace FreeEnd.RightMass

open HalfStrip HalfStrip.Corner MeasureTheory Set Filter Topology

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
include hc hc1

/-- The image of the strip. -/
theorem image_T : T c '' strip = strip ∩ {p | 1 < c ^ 2 * Real.cosh p.1} := by
  ext q; constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨th_pos hc hc1 p.1, hp.2⟩, ?_⟩
    change 1 < c ^ 2 * Real.cosh (th c p.1)
    rw [U_th hc hc1]
    exact Real.one_lt_cosh.2 (ne_of_gt hp.1)
  · rintro ⟨hq, h⟩
    replace h : 1 < c ^ 2 * Real.cosh q.1 := h
    refine ⟨(Real.arcosh (c ^ 2 * Real.cosh q.1), q.2), ⟨Real.arcosh_pos h, hq.2⟩, Prod.ext ?_ rfl⟩
    change Real.arcosh (Real.cosh (Real.arcosh (c ^ 2 * Real.cosh q.1)) / c ^ 2) = q.1
    rw [Real.cosh_arcosh h.le, mul_div_cancel_left₀ _ (by positivity), Real.arcosh_cosh (le_of_lt hq.1)]

theorem injOn_T : InjOn (T c) strip := fun p hp p' hp' h => by
  have h1 : th c p.1 = th c p'.1 := congrArg Prod.fst h
  have h2 := U_th hc hc1 p.1
  rw [h1, U_th hc hc1] at h2
  have h3 : (T c p).2 = (T c p').2 := congrArg Prod.snd h
  refine Prod.ext ?_ h3
  rw [← Real.arcosh_cosh (le_of_lt hp.1), ← h2, Real.arcosh_cosh (le_of_lt hp'.1)]

omit hc hc1 in
/-- The derivative of the substitution. -/
noncomputable def dT (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ := (J c p.1 • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)

theorem hasFDerivAt_T (p : ℝ × ℝ) : HasFDerivAt (T c) (dT c p) p := by
  have h1 : HasFDerivAt (th c) (J c p.1 • ContinuousLinearMap.id ℝ ℝ) p.1 := by
    refine (hasDerivAt_th hc hc1 p.1).hasFDerivAt.congr_fderiv ?_
    ext; simp
  exact HasFDerivAt.prodMap p h1 (hasFDerivAt_id p.2)

omit hc hc1 in
theorem det_dT (p : ℝ × ℝ) : (dT c p).det = J c p.1 := by
  have : ((dT c p : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
      (J c p.1 • LinearMap.id (R := ℝ) (M := ℝ)).prodMap (LinearMap.id (R := ℝ) (M := ℝ)) := by
    ext <;> simp [dT]
  rw [ContinuousLinearMap.det, this, LinearMap.det_prodMap, LinearMap.det_smul]
  simp

theorem integral_T (h : ℝ × ℝ → ℝ) : ∫ p in strip ∩ {p | 1 < c ^ 2 * Real.cosh p.1}, h p = ∫ p in strip, J c p.1 * h (T c p) := by
  rw [← image_T hc hc1, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_strip
    (fun p _ => (hasFDerivAt_T hc hc1 p).hasFDerivWithinAt) (injOn_T hc hc1)]
  exact setIntegral_congr_fun measurableSet_strip fun p hp => by
    simp only [det_dT, abs_of_pos (J_pos hc hc1 (show 0 < p.1 from hp.1)), smul_eq_mul]

theorem integrableOn_T (h : ℝ × ℝ → ℝ) :
    IntegrableOn h (strip ∩ {p | 1 < c ^ 2 * Real.cosh p.1}) ↔ IntegrableOn (fun p => J c p.1 * h (T c p)) strip := by
  rw [← image_T hc hc1, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_strip
    (fun p _ => (hasFDerivAt_T hc hc1 p).hasFDerivWithinAt) (injOn_T hc hc1)]
  exact integrableOn_congr_fun (fun p hp => by
    simp only [det_dT, abs_of_pos (J_pos hc hc1 (show 0 < p.1 from hp.1)), smul_eq_mul]) measurableSet_strip

variable {closed : Prop} {F : ℝ × ℝ → ℝ} (hF : IsCore closed F)
include hF

/-- The mass of the function does not decrease. -/
theorem mass_move : ∫ p in strip, cutU c F p ^ 2 ≤ ∫ p in strip, cutU c F (T c p) ^ 2 := by
  have h1 : ∫ p in strip, cutU c F p ^ 2 = ∫ p in strip ∩ {p | 1 < c ^ 2 * Real.cosh p.1}, cutU c F p ^ 2 := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun p => cutU c F p ^ 2) measurableSet_strip inter_subset_left fun p hp => ?_
    have h2 : ¬ 1 < c ^ 2 * Real.cosh p.1 := fun h => hp.2 ⟨hp.1, h⟩
    simp only [cutU]; rw [chi_zero (by linarith)]; ring
  have i1 := (core_memLp (core_cutU hF c)).integrable_sq
  have i2 := (core_memLp (core_move hc hc1 hF)).integrable_sq
  rw [h1, integral_T hc hc1 fun p => cutU c F p ^ 2]
  exact setIntegral_mono_on ((integrableOn_T hc hc1 fun p => cutU c F p ^ 2).1 (IntegrableOn.mono_set i1 inter_subset_left)) i2 measurableSet_strip
    fun p _ => mul_le_of_le_one_left (sq_nonneg _) (J_le_one hc hc1 p.1)

/-- The norm of the image does not increase. -/
theorem image_move (lam : ℝ) :
    ∫ p in strip, lop lam 1 (fun p => cutU c F (T c p)) p ^ 2 ≤ ∫ p in strip, lop lam c (cutU c F) p ^ 2 := by
  have hf := core_cutU hF c
  have i1 : IntegrableOn (fun p => lop lam c (cutU c F) p ^ 2) strip := (lop_memLp hf lam c).integrable_sq
  have i2 := (lop_memLp (core_move hc hc1 hF) lam 1).integrable_sq
  have i3 := (integrableOn_T hc hc1 fun p => lop lam c (cutU c F) p ^ 2).1 (i1.mono_set inter_subset_left)
  refine (setIntegral_mono_on i2 i3 measurableSet_strip fun p hp => ?_).trans ?_
  · have h0 := (J_pos hc hc1 (show 0 < p.1 from hp.1)).le
    change _ ≤ J c p.1 * lop lam c (cutU c F) (T c p) ^ 2
    rw [lop_move hc hc1 lam (core_two hf), mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [J_le_one hc hc1 p.1]
  · rw [← integral_T hc hc1 fun p => lop lam c (cutU c F) p ^ 2]
    exact setIntegral_mono_set i1 (.of_forall fun p => sq_nonneg _) inter_subset_left.eventuallyLE

end FreeEnd.RightMass
