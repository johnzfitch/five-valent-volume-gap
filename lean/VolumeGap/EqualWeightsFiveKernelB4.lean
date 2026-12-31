/-
The slice `j₁ = 5/2`, small legs: rows `65 ≤ a₂ ≤ 70` of the sweep `B`, checked by the kernel.
-/
import VolumeGap.EqualWeightsFiveSweep

namespace VolumeGap

set_option maxRecDepth 100000

theorem fiveB_65 : allT sweepB 65 6 = true := by decide +kernel

end VolumeGap
