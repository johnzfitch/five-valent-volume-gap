/-
The defect of the mean map on a compact interval, part 1: Hilbert space. If `J` is an isometry, `Z` a closed subspace, and every `h` is `J* z` for some `z ∈ Z` with `‖z‖ ≤ C ‖h‖`,
then `B = J* (1 - P) J` has norm below one; its form is the square of the distance of `J h` to `Z`. A criterion for compactness.
-/
import Mathlib

namespace WaveTransform.Defect

open Filter Topology ContinuousLinearMap

set_option linter.unusedSectionVars false

variable {E Y F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The part of `J` outside `Z`. -/
noncomputable def off (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (J : Y →L[ℝ] E) : Y →L[ℝ] E := J - Z.starProjection ∘L J

theorem off_apply (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (J : Y →L[ℝ] E) (h : Y) : off Z J h = J h - Z.starProjection (J h) := rfl

theorem norm_off_le (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (J : Y →L[ℝ] E) (h : Y) {z : E} (hz : z ∈ Z) : ‖off Z J h‖ ≤ ‖J h - z‖ := by
  rw [off_apply, Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ (⟨z, hz⟩ : Z)

theorem norm_off (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (J : Y →L[ℝ] E) (h : Y) : ‖off Z J h‖ = Metric.infDist (J h) (Z : Set E) := by
  refine le_antisymm ((Metric.le_infDist ⟨0, Z.zero_mem⟩).2 fun z hz => ?_) ?_
  · rw [dist_eq_norm]; exact norm_off_le Z J h hz
  · rw [off_apply, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem (Submodule.starProjection_apply_mem _ _)

theorem sq_off (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (J : Y →L[ℝ] E) (h : Y) : ‖off Z J h‖ ^ 2 = ‖J h‖ ^ 2 - ‖Z.starProjection (J h)‖ ^ 2 := by
  have h1 : inner ℝ (J h - Z.starProjection (J h)) (Z.starProjection (J h)) = 0 := Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _)
  have h2 : ‖J h‖ ^ 2 = ‖off Z J h‖ ^ 2 + ‖Z.starProjection (J h)‖ ^ 2 := by
    have := norm_add_sq_real (J h - Z.starProjection (J h)) (Z.starProjection (J h))
    rw [h1, sub_add_cancel] at this; rw [off_apply]; linarith
  linarith

/-- `J* (1 - P) = J* (1 - P)²`. -/
theorem adjoint_off (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (J : Y →L[ℝ] E) (h : Y) : adjoint (off Z J) (off Z J h) = adjoint J (off Z J h) := by
  refine ext_inner_right ℝ fun k => ?_
  rw [adjoint_inner_left, adjoint_inner_left, off_apply Z J k, inner_sub_right, off_apply Z J h, Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _), sub_zero]

/-- The abstract theorem. -/
theorem exists_defect (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] (J : Y →L[ℝ] E) (hJ : ∀ h, ‖J h‖ = ‖h‖) {C : ℝ}
    (hC : ∀ h, ∃ z ∈ Z, inner ℝ z (J h) = ‖h‖ ^ 2 ∧ ‖z‖ ≤ C * ‖h‖) (hc : IsCompactOperator (adjoint J ∘L off Z J)) :
    ∃ B : Y →L[ℝ] Y, B.IsPositive ∧ IsCompactOperator B ∧ ‖B‖ < 1 ∧ ∀ h, inner ℝ h (B h) = Metric.infDist (J h) (Z : Set E) ^ 2 := by
  refine ⟨adjoint (off Z J) ∘L off Z J, ContinuousLinearMap.isPositive_adjoint_comp_self _, ?_, ?_, fun h => ?_⟩
  · have : adjoint (off Z J) ∘L off Z J = adjoint J ∘L off Z J := ContinuousLinearMap.ext fun h => adjoint_off Z J h
    rw [this]; exact hc
  · set C' := max C 1
    have hC' : 1 ≤ C' := le_max_right _ _
    have h0 : (0 : ℝ) < C' := by linarith
    have hl : (1 / C') ^ 2 ≤ 1 := by rw [div_pow, one_pow, div_le_one (by positivity)]; exact one_le_pow₀ hC'
    have h1 : ‖off Z J‖ ≤ √(1 - (1 / C') ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun h => ?_
      rcases eq_or_ne h 0 with rfl | hh
      · simp
      have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
      obtain ⟨z, hz, e1, e2⟩ := hC h
      have h2 : inner ℝ z (J h) = inner ℝ z (Z.starProjection (J h)) := by
        have := Submodule.starProjection_inner_eq_zero (K := Z) (J h) z hz
        rw [real_inner_comm, inner_sub_right] at this; linarith
      have h3 : ‖h‖ ^ 2 ≤ C' * ‖h‖ * ‖Z.starProjection (J h)‖ := by
        rw [← e1, h2]
        refine (real_inner_le_norm _ _).trans ?_
        gcongr
        exact e2.trans (by gcongr; exact le_max_left _ _)
      have h4 : 1 / C' * ‖h‖ ≤ ‖Z.starProjection (J h)‖ := by
        rw [one_div, inv_mul_le_iff₀ h0]; nlinarith
      have h5 := pow_le_pow_left₀ (by positivity) h4 2
      have h6 := sq_off Z J h
      rw [hJ] at h6
      refine (Real.le_sqrt_of_sq_le (y := (1 - (1 / C') ^ 2) * ‖h‖ ^ 2) (by rw [mul_pow] at h5; linarith)).trans_eq ?_
      rw [Real.sqrt_mul (by linarith), Real.sqrt_sq hn.le]
    rw [ContinuousLinearMap.norm_adjoint_comp_self]
    have h7 : √(1 - (1 / C') ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; have : 0 < (1 / C') ^ 2 := by positivity
      linarith
    nlinarith [norm_nonneg (off Z J)]
  · rw [comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq, norm_off]

/-- An operator that is small up to finitely many bounded functionals is compact. -/
theorem compact_of_approx (T : E →L[ℝ] F) [CompleteSpace F] (h : ∀ ε > 0, ∃ (N : ℕ) (Λ : E →L[ℝ] (Fin N → ℝ)), ∀ x, ‖T x‖ ≤ ε * ‖x‖ + ‖Λ x‖) : IsCompactOperator T := by
  choose N Λ hΛ using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  let V : ℕ → Submodule ℝ E := fun n => (Λ n).ker
  have hV : ∀ n, IsClosed (V n : Set E) := fun n => (Λ n).isClosed_ker
  have : ∀ n, CompleteSpace (V n) := fun n => (hV n).completeSpace_coe
  have hf : ∀ n, FiniteDimensional ℝ (V n)ᗮ := fun n => by
    refine FiniteDimensional.of_injective ((Λ n).toLinearMap ∘ₗ (V n)ᗮ.subtype) ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
    have h1 : (x : E) ∈ V n := hx
    exact Subtype.ext ((Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint (V n))) _ h1 x.2)
  refine isCompactOperator_of_tendsto (F := fun n => T ∘L (V n)ᗮ.starProjection) (l := atTop) (tendsto_iff_norm_sub_tendsto_zero.2 ?_) (Eventually.of_forall fun n => ?_)
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have h1 : (T ∘L (V n)ᗮ.starProjection - T) x = -T ((V n).starProjection x) := by
      have h2 := Submodule.starProjection_add_starProjection_orthogonal (K := V n) x
      have h3 : T x = T ((V n).starProjection x) + T ((V n)ᗮ.starProjection x) := by rw [← map_add, h2]
      rw [_root_.sub_apply, comp_apply, h3]; abel
    have h4 : Λ n ((V n).starProjection x) = 0 := (Submodule.starProjection_apply_mem (V n) x : _ ∈ (Λ n).ker)
    rw [h1, norm_neg]
    refine (hΛ n _).trans ?_
    rw [h4, norm_zero, add_zero]
    gcongr
    exact Submodule.norm_starProjection_apply_le _ _
  · have : ProperSpace (V n)ᗮ := FiniteDimensional.proper ℝ _
    have h1 : IsCompactOperator (T ∘L (V n)ᗮ.subtypeL) := isCompactOperator_of_locallyCompactSpace_rng _
    exact h1.comp_clm (V n)ᗮ.orthogonalProjectionOnto

end WaveTransform.Defect
