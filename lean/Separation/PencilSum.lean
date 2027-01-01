/-
Analytic perturbation theory: the eigenspaces of a symmetric operator, for a positive form that need not be the inner product, have dimensions with the full sum.
-/
import Mathlib

namespace Separation.Pencil

open Module

/-- The inner product of a positive symmetric form. -/
@[reducible] noncomputable def coreOf {V : Type*} [AddCommGroup V] [Module ℝ V] (p : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ps : ∀ x y, p x y = p y x) (pp : ∀ x, x ≠ 0 → 0 < p x x) : InnerProductSpace.Core ℝ V where
  inner x y := p x y
  conj_inner_symm x y := by simp [ps x y]
  re_inner_nonneg x := by
    by_cases h : x = 0
    · simp [h]
    · simpa using (pp x h).le
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x h := by by_contra hne; exact (pp x hne).ne' h

/-- The dimensions of the eigenspaces. -/
theorem sum_finrank {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (p : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ps : ∀ x y, p x y = p y x) (pp : ∀ x, x ≠ 0 → 0 < p x x) (T : V →ₗ[ℝ] V)
    (hT : ∀ x y, p (T x) y = p x (T y)) :
    ∃ Z : Finset ℝ, (∀ κ, κ ∈ Z ↔ End.eigenspace T κ ≠ ⊥) ∧ ∑ κ ∈ Z, finrank ℝ (End.eigenspace T κ) = finrank ℝ V := by
  let c := coreOf p ps pp
  let : NormedAddCommGroup V := c.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  have hs : T.IsSymmetric := fun x y => hT x y
  classical
  have h1 := hs.direct_sum_isInternal
  have h2 := (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun μ : End.Eigenvalues T => End.eigenspace T (μ : ℝ)) h1).finrank_eq
  rw [finrank_directSum] at h2
  refine ⟨Finset.univ.image fun μ : End.Eigenvalues T => (μ : ℝ), fun κ => ?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 h
      exact μ.2
    · intro h
      exact Finset.mem_image.2 ⟨⟨κ, h⟩, Finset.mem_univ _, rfl⟩
  · exact (Finset.sum_image fun a _ b _ h => Subtype.ext h).trans h2

end Separation.Pencil
