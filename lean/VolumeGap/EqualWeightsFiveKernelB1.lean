/-
The slice `j₁ = 5/2`, small legs: rows `1 ≤ a₂ ≤ 47` of the sweep `B`, checked by the kernel.
-/
import VolumeGap.EqualWeightsFiveSweep

namespace VolumeGap

set_option maxRecDepth 100000

theorem fiveB_1 : allT sweepB 1 47 = true := by decide +kernel

end VolumeGap
