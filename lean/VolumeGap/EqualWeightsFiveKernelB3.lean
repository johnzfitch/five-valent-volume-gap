/-
The slice `j₁ = 5/2`, small legs: rows `58 ≤ a₂ ≤ 64` of the sweep `B`, checked by the kernel.
-/
import VolumeGap.EqualWeightsFiveSweep

namespace VolumeGap

set_option maxRecDepth 100000

theorem fiveB_58 : allT sweepB 58 7 = true := by decide +kernel

end VolumeGap
