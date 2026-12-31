/-
The slice `j₁ = 5/2`, small legs: the blocks with differences of the pairs that are at most `3` in sum, checked by the kernel.
-/
import VolumeGap.EqualWeightsFiveSweep

namespace VolumeGap

set_option maxRecDepth 100000

theorem fiveC_1 : allT sweepC 1 70 = true := by decide +kernel

end VolumeGap
