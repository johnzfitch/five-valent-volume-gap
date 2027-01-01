/-
Sums of joint eigenvectors that are tested on a smaller space of test functions.
-/
import Separation.GroObs

namespace Separation.Gro

open Module

variable {Z Ψ Φ : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup Ψ] [Module ℝ Ψ] [AddCommGroup Φ] [Module ℝ Φ]

/-- Vectors in different eigenspaces with the sum zero. -/
lemma sum_eig {W : Type*} [AddCommGroup W] [Module ℝ W] (T : End ℝ W) (s : Finset ℝ) (y : ℝ → W) (hy : ∀ κ ∈ s, T (y κ) = κ • y κ) (h : ∑ κ ∈ s, y κ = 0) : ∀ κ ∈ s, y κ = 0 := by
  classical
  intro κ hκ
  refine Submodule.disjoint_def.1 (End.eigenspaces_iSupIndep T κ) _ (End.mem_eigenspace_iff.2 (hy κ hκ)) ?_
  rw [← Finset.add_sum_erase s _ hκ] at h
  rw [eq_neg_of_add_eq_zero_left h]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun κ' h' => ?_)
  exact Submodule.mem_iSup_of_mem κ' (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase h') (End.mem_eigenspace_iff.2 (hy κ' (Finset.mem_of_mem_erase h'))))

/-- The joint vectors for the value `μ`. -/
def Js (E : Submodule ℝ Z) (v : Z →ₗ[ℝ] Ψ →ₗ[ℝ] ℝ) (D : Ψ →ₗ[ℝ] Ψ) (μ : ℝ) : Submodule ℝ Z where
  carrier := {z | z ∈ E ∧ ∀ ψ, v z (D ψ) = μ * v z ψ}
  add_mem' := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => ⟨E.add_mem a1 b1, fun ψ => by rw [map_add, LinearMap.add_apply, LinearMap.add_apply, a2, b2]; ring⟩
  zero_mem' := ⟨E.zero_mem, fun ψ => by simp⟩
  smul_mem' := fun c z ⟨a1, a2⟩ => ⟨E.smul_mem c a1, fun ψ => by rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, a2]; simp only [smul_eq_mul]; ring⟩

variable {E : Submodule ℝ Z} {v : Z →ₗ[ℝ] Ψ →ₗ[ℝ] ℝ} {D : Ψ →ₗ[ℝ] Ψ} {i : Φ →ₗ[ℝ] Ψ} {D' : Φ →ₗ[ℝ] Φ}

/-- The two consequences: a sum of joint vectors that the small space does not see is zero, and a vector that is joint for the small space is joint. -/
theorem local_joint (hD : ∀ φ, i (D' φ) = D (i φ)) (hs : (E : Set Z) ⊆ Submodule.span ℝ (⋃ μ, (Js E v D μ : Set Z))) (h0 : ∀ μ, ∀ z ∈ Js E v D μ, (∀ φ, v z (i φ) = 0) → z = 0) :
    (∀ z ∈ E, (∀ φ, v z (i φ) = 0) → z = 0) ∧ ∀ μ, ∀ z ∈ E, (∀ φ, v z (i (D' φ)) = μ * v z (i φ)) → z ∈ Js E v D μ := by
  classical
  let u : Z →ₗ[ℝ] (Φ →ₗ[ℝ] ℝ) := (LinearMap.lcomp ℝ ℝ i) ∘ₗ v
  let T : End ℝ (Φ →ₗ[ℝ] ℝ) := LinearMap.lcomp ℝ ℝ D'
  have hu : ∀ κ, ∀ z ∈ Js E v D κ, T (u z) = κ • u z := fun κ z hz => LinearMap.ext fun φ => by
    show v z (i (D' φ)) = κ * v z (i φ)
    rw [hD]; exact hz.2 _
  have dec : ∀ z ∈ E, ∃ f : ℝ →₀ Z, (∀ κ, f κ ∈ Js E v D κ) ∧ ∑ κ ∈ f.support, f κ = z := fun z hz => by
    have h1 := hs hz
    rw [Submodule.span_iUnion] at h1
    simp only [Submodule.span_eq] at h1
    exact (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h1
  have key : ∀ μ, ∀ z ∈ E, (∀ φ, v z (i (D' φ)) = μ * v z (i φ)) → z ∈ Js E v D μ := fun μ z hz hμ => by
    obtain ⟨f, f1, f2⟩ := dec z hz
    have h2 : T (u z) = μ • u z := LinearMap.ext hμ
    let y : ℝ → (Φ →ₗ[ℝ] ℝ) := fun κ => u (f κ) - if κ = μ then u z else 0
    have h3 := sum_eig T (insert μ f.support) y (fun κ _ => by
      simp only [y]
      by_cases hκ : κ = μ
      · rw [ite_eq_left hκ, map_sub, smul_sub, hu κ _ (f1 κ), h2, hκ]
      · rw [ite_eq_right hκ, sub_zero, hu κ _ (f1 κ)]) (by
      simp only [y]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (insert μ f.support) μ, ite_eq_left (Finset.mem_insert_self _ _), ← map_sum]
      have h4 : ∑ κ ∈ insert μ f.support, f κ = z := by
        rw [← f2]
        exact (Finset.sum_subset (Finset.subset_insert _ _) fun κ _ hκ => Finsupp.notMem_support_iff.1 hκ).symm
      rw [h4, sub_self])
    have h5 : ∀ κ ∈ f.support, κ ≠ μ → f κ = 0 := fun κ hκ hne => h0 κ _ (f1 κ) fun φ => by
      have := h3 κ (Finset.mem_insert_of_mem hκ)
      simp only [y] at this
      rw [ite_eq_right hne, sub_zero] at this
      exact LinearMap.congr_fun this φ
    have h6 : z = f μ := by
      rw [← f2]
      by_cases hm : μ ∈ f.support
      · exact Finset.sum_eq_single_of_mem μ hm h5
      · rw [Finsupp.notMem_support_iff.1 hm]
        exact Finset.sum_eq_zero fun κ hκ => h5 κ hκ fun h => hm (h ▸ hκ)
    rw [h6]; exact f1 μ
  exact ⟨fun z hz h => h0 0 z (key 0 z hz fun φ => by rw [h, h, mul_zero]) h, key⟩

end Separation.Gro
