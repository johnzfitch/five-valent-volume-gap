/-
The slice `j₁ = 3/2`, small legs: the runs of the checker, in the kernel (second part).
-/
import VolumeGap.EqualWeightsSweepKernelT

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem famT_54 : ∀ i < 10, famT (54 + i) = true := by decide +kernel
theorem famT_64 : ∀ i < 8, famT (64 + i) = true := by decide +kernel

theorem famT_all {v : ℕ} (hv : v < 72) : famT v = true := by
  rcases (show v < 30 ∨ 30 ≤ v ∧ v < 44 ∨ 44 ≤ v ∧ v < 54 ∨ 54 ≤ v ∧ v < 64 ∨ 64 ≤ v by omega) with
    h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · simpa using famT_0 v h
  · simpa [Nat.add_sub_cancel' h] using famT_30 (v - 30) (by omega)
  · simpa [Nat.add_sub_cancel' h] using famT_44 (v - 44) (by omega)
  · simpa [Nat.add_sub_cancel' h] using famT_54 (v - 54) (by omega)
  · simpa [Nat.add_sub_cancel' h] using famT_64 (v - 64) (by omega)

end VolumeGap
