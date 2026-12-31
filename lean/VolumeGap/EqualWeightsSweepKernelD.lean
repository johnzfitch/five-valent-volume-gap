/-
The slice `j₁ = 2`, small legs: the runs of the checker, in the kernel.
-/
import VolumeGap.EqualWeightsSweepCode

namespace VolumeGap

set_option Elab.async false
set_option maxRecDepth 100000

theorem famD_0 : ∀ i < 30, famD (0 + i) = true := by decide +kernel
theorem famD_30 : ∀ i < 14, famD (30 + i) = true := by decide +kernel
theorem famD_44 : ∀ i < 10, famD (44 + i) = true := by decide +kernel

/-- The blocks of the legs `(k, k + 1, l, l + 1)`. -/
def pairSums : List (ℤ × ℤ) :=
  [(5, 9), (5, 11), (5, 13), (7, 11), (7, 13), (9, 13), (9, 15), (11, 15), (13, 17), (15, 19), (17, 21)]
theorem pairD_all : ∀ e ∈ pairSums, pairD e.1 e.2 = true := by decide +kernel

end VolumeGap
