/-
The slice `j₁ = 3/2`, small legs: the runs of the checker, in the kernel.
-/
import VolumeGap.EqualWeightsSweepCode

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem famT_0 : ∀ i < 30, famT (0 + i) = true := by decide +kernel
theorem famT_30 : ∀ i < 14, famT (30 + i) = true := by decide +kernel
theorem famT_44 : ∀ i < 10, famT (44 + i) = true := by decide +kernel

theorem shortT_all : shortT 4 0 = true ∧ shortT 5 1 = true ∧ shortT 6 0 = true ∧ shortT 6 2 = true := by decide +kernel

end VolumeGap
