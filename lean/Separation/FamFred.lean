/-
The analytic family, abstract part 1: a nonzero value of a compact symmetric operator is isolated in the sense of the pencil.
-/
import Separation.PencilSplit
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace Separation.Fam

open ContinuousLinearMap Module Pencil

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **The Fredholm alternative** for a compact symmetric operator. -/
theorem isolated {B : G →L[ℝ] G} (hB : IsCompactOperator B) (hs : ∀ x y, inner ℝ (B x) y = inner ℝ x (B y)) {θ : ℝ} (h0 : θ ≠ 0) : Isolated (ContinuousLinearMap.id ℝ G) B θ := by
  have mk : ∀ x, x ∈ ker (ContinuousLinearMap.id ℝ G) B θ ↔ B x = θ • x := fun x => mem_ker
  have fd : FiniteDimensional ℝ (ker (ContinuousLinearMap.id ℝ G) B θ) := by
    have h1 := ContinuousLinearMap.finite_dimensional_eigenspace hB θ h0
    have h2 : ker (ContinuousLinearMap.id ℝ G) B θ = End.eigenspace B.toLinearMap θ := by
      ext x; rw [mk, End.mem_eigenspace_iff]; rfl
    rwa [h2]
  refine ⟨fun x y => rfl, hs, fd, fun x _ hx => real_inner_self_pos.2 hx, fun y hy => ?_⟩
  set K := ker (ContinuousLinearMap.id ℝ G) B θ with hK
  let P : G →L[ℝ] G := K.starProjection
  have hP : IsCompactOperator P := by
    have : ProperSpace K := FiniteDimensional.proper_real K
    exact (isCompactOperator_id.comp_clm K.orthogonalProjectionOnto).clm_comp K.subtypeL
  have hT : IsCompactOperator (B + P : G →L[ℝ] G) := hB.add hP
  have perp : ∀ x, (B - θ • ContinuousLinearMap.id ℝ G) x ∈ Kᗮ := fun x => by
    rw [Submodule.mem_orthogonal]
    intro k hk
    have := (mk k).1 hk
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [inner_sub_right, ← hs, this, inner_smul_left, inner_smul_right]; simp
  -- the part in the kernel is seen by the projection
  have split : ∀ x y, y ∈ Kᗮ → (B + P) x - θ • x = y → P x = 0 ∧ (B - θ • ContinuousLinearMap.id ℝ G) x = y := fun x y hy h => by
    have h1 : P x = y - (B - θ • ContinuousLinearMap.id ℝ G) x := by
      rw [← h]; simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply]; abel
    have h2 : P x ∈ Kᗮ := by rw [h1]; exact Submodule.sub_mem _ hy (perp x)
    have h3 : P x ∈ K := K.starProjection_apply_mem x
    have h4 : P x = 0 := by
      have := (Submodule.mem_orthogonal K _).1 h2 _ h3
      exact inner_self_eq_zero.1 this
    exact ⟨h4, by rw [h4] at h1; exact (sub_eq_zero.1 h1.symm).symm⟩
  rcases IsCompactOperator.hasEigenvalue_or_mem_resolventSet hT h0 with h | h
  · obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have h1 : (B + P) x = θ • x := End.mem_eigenspace_iff.1 hx.1
    obtain ⟨h2, h3⟩ := split x 0 (Submodule.zero_mem _) (by rw [h1, sub_self])
    have h4 : x ∈ K := (mk x).2 (by simpa [sub_eq_zero] using h3)
    have h5 : P x = x := Submodule.starProjection_eq_self_iff.2 h4
    exact absurd (h5.symm.trans h2) hx.2
  · have h1 : IsUnit (algebraMap ℝ (G →L[ℝ] G) θ - (B + P)) := h
    obtain ⟨u, hu⟩ := h1
    let x := -((↑u⁻¹ : G →L[ℝ] G) y)
    have h2 : (algebraMap ℝ (G →L[ℝ] G) θ - (B + P)) x = -y := by
      rw [← hu]; simp only [x, map_neg]
      rw [← mul_apply_eq_comp, Units.mul_inv]; rfl
    refine ⟨x, (split x y hy ?_).2⟩
    have h3 : (algebraMap ℝ (G →L[ℝ] G) θ - (B + P)) x = θ • x - (B + P) x := by
      rw [sub_apply]; congr 1
    rw [h3] at h2
    rw [← neg_sub, h2, neg_neg]

end Separation.Fam
