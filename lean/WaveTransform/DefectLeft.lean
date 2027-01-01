/-
The defect of the mean map, part 3: the left end. The compactness is that of the mean on the closed range of `H` (`PrescribedMean/LeftComp.lean`).
-/
import WaveTransform.DefectLift
import PrescribedMean.LeftComp
import PrescribedMean.LeftDense

namespace WaveTransform.Defect

open MeasureTheory Set Filter Topology PrescribedMean
open scoped ENNReal

section
variable {E Y X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- If the mean `T` is compact on the closed range `R`, then `J* (1 - P) J` is compact for every `J` that factors through the lift `j = T*`. -/
theorem compact_of_range {R Z : Submodule ℝ E} [Z.HasOrthogonalProjection] (hz : Z = Rᗮ) {T : E →L[ℝ] X} {j : X →L[ℝ] E}
    (hj : ∀ h x, inner ℝ (j h) x = inner ℝ h (T x)) {P : E →L[ℝ] E} (hP : ∀ x, P x ∈ R ∧ x - P x ∈ Rᗮ) (hT : IsCompactOperator (T ∘L P)) {J : Y →L[ℝ] E} {S : Y →L[ℝ] X}
    (hJ : J = j ∘L S) : IsCompactOperator (ContinuousLinearMap.adjoint J ∘L off Z J) := by
  have h2 : ∀ x : E, x - Z.starProjection x = P x := fun x => by
    have : Z.starProjection x = x - P x := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hz ▸ (hP x).2) fun w hw => ?_
      rw [sub_sub_cancel]
      exact (Submodule.mem_orthogonal _ _).1 (hz ▸ hw) _ (hP x).1
    rw [this, sub_sub_cancel]
  have h4 : ContinuousLinearMap.adjoint J ∘L off Z J = ContinuousLinearMap.adjoint S ∘L (T ∘L P) ∘L J := by
    refine ContinuousLinearMap.ext fun h => ext_inner_left ℝ fun k => ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, off_apply, h2, ← hj, hJ]
    simp only [ContinuousLinearMap.comp_apply]
  rw [h4]
  exact (hT.comp_clm J).clm_comp (ContinuousLinearMap.adjoint S)
end

theorem left_compact {m dn : ℕ} (he : Even dn) (hmn : 2 * m ≤ dn) {K : Set ℝ} (hK : MeasurableSet K) (hKI : K ⊆ Ioi 0) [(zeroModes (leftGraph m dn)).HasOrthogonalProjection] :
    IsCompactOperator (ContinuousLinearMap.adjoint (lift hK hKI) ∘L off (zeroModes (leftGraph m dn)) (lift hK hKI)) := by
  have hcl : CompleteSpace (LeftRange.rng m dn) := (LeftComp.rng_closed m dn).completeSpace_coe
  have hz : zeroModes (leftGraph m dn) = (LeftRange.rng m dn)ᗮ := Submodule.ext fun Z => LeftDense.mem_zeroModes
  have h1 : IsCompactOperator (LeftMean.tm ∘L (LeftRange.rng m dn).starProjection) := (LeftComp.tmq_cpt he hmn).isCompactOperator
  have h2 : ∀ x : HalfStrip.H, (LeftRange.rng m dn).starProjection x ∈ LeftRange.rng m dn ∧ x - (LeftRange.rng m dn).starProjection x ∈ (LeftRange.rng m dn)ᗮ :=
    fun x => ⟨Submodule.starProjection_apply_mem _ x, Submodule.sub_starProjection_mem_orthogonal x⟩
  obtain ⟨X, hX, -⟩ := exists_ext hK hKI
  have h3 : lift hK hKI = LeftMean.jm ∘L X := by
    refine ContinuousLinearMap.ext fun h => Lp.ext ?_
    have q1 : QuasiMeasurePreserving Prod.fst (volume.restrict (cyl (Ioi 0))) (volume.restrict (Ioi (0 : ℝ))) := by
      rw [cyl_prod]; exact Measure.quasiMeasurePreserving_fst
    filter_upwards [lift_ae hK hKI h, LeftMean.jm_ae (X h), q1.ae (hX h)] with p a1 a2 a3
    refine a1.trans (Eq.trans ?_ a2.symm)
    rw [a3, Function.comp]
    by_cases hs : p.1 ∈ K <;> simp [hs]
  exact compact_of_range (E := Cyl (Ioi 0)) hz LeftMean.inner_jm h2 h1 h3

end WaveTransform.Defect
