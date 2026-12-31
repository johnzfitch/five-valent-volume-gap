/-
The slice `j₁ = 2`, small legs: the runs of the checker, in the kernel (second part).
-/
import VolumeGap.EqualWeightsSweepKernelD

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem famD_54 : ∀ i < 10, famD (54 + i) = true := by decide +kernel
theorem famD_64 : ∀ i < 8, famD (64 + i) = true := by decide +kernel

theorem famD_all {v : ℕ} (hv : v < 72) : famD v = true := by
  rcases (show v < 30 ∨ 30 ≤ v ∧ v < 44 ∨ 44 ≤ v ∧ v < 54 ∨ 54 ≤ v ∧ v < 64 ∨ 64 ≤ v by omega) with
    h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · simpa using famD_0 v h
  · simpa [Nat.add_sub_cancel' h] using famD_30 (v - 30) (by omega)
  · simpa [Nat.add_sub_cancel' h] using famD_44 (v - 44) (by omega)
  · simpa [Nat.add_sub_cancel' h] using famD_54 (v - 54) (by omega)
  · simpa [Nat.add_sub_cancel' h] using famD_64 (v - 64) (by omega)

end VolumeGap
