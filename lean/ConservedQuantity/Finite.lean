/-
The statements of Theorems 1.1 and 1.2 on vectors of the invariant space.
-/
import ConservedQuantity.RingSum

namespace ConservedQuantity

open Matrix Finset VolumeGap Racah

variable {a : Fin 5 → ℕ}

lemma casR_eq (s : ℕ) : cas s = (casR s : ℂ) := by unfold cas casR; push_cast; ring

/-- Formula (5) on a vector. -/
theorem transfer_vec (u : ℂ) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (transfer a u) ψ =
      (u ^ 4 - 1 / 2 * ((casR (a 0) - (casR (a 1) + casR (a 2) + casR (a 3) + casR (a 4)) : ℝ) : ℂ) * u ^ 2) • ψ -
        u • toEuclideanLin (opT a) ψ + toEuclideanLin (opQ a) ψ := by
  rw [mem_invariantSpace] at hψ
  have hE : ∀ k, tot a k * replicateCol Unit (WithLp.ofLp ψ) = 0 := fun k => by
    ext x y; exact congrFun (congrArg WithLp.ofLp (hψ k)) x
  have h := transfer_mul_inv hE u
  simp only [casR_eq] at h
  ext x
  have h1 := congrFun (congrFun h x) ()
  push_cast
  exact h1

/-- An operator that commutes with all `t(u)` and preserves the invariant space commutes with `T` and `Q` there. -/
theorem comm_of_transfer {B : Op a} (hB : IsScalar a B) (h : ∀ u, B * transfer a u = transfer a u * B)
    {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin B (toEuclideanLin (opT a) ψ) = toEuclideanLin (opT a) (toEuclideanLin B ψ) ∧
      toEuclideanLin B (toEuclideanLin (opQ a) ψ) = toEuclideanLin (opQ a) (toEuclideanLin B ψ) := by
  have hc : ∀ u, toEuclideanLin B (toEuclideanLin (transfer a u) ψ) = toEuclideanLin (transfer a u) (toEuclideanLin B ψ) := by
    intro u
    have : B *ᵥ (transfer a u *ᵥ WithLp.ofLp ψ) = transfer a u *ᵥ (B *ᵥ WithLp.ofLp ψ) := by
      rw [mulVec_mulVec, h, mulVec_mulVec]
    exact congrArg (WithLp.toLp 2) this
  have h0 := hc 0
  have h1 := hc 1
  rw [transfer_vec _ hψ, transfer_vec _ (hB.mem hψ)] at h0 h1
  simp only [map_add, map_sub, map_smul] at h0 h1
  have hQ : toEuclideanLin B (toEuclideanLin (opQ a) ψ) = toEuclideanLin (opQ a) (toEuclideanLin B ψ) := by
    simpa using h0
  refine ⟨?_, hQ⟩
  rw [hQ] at h1
  simpa using h1

end ConservedQuantity
