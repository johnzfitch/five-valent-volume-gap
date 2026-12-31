/-
The slice `j₁ = 5/2`, small legs: rows `48 ≤ a₂ ≤ 57` of the sweep `B`, checked by the kernel.
-/
import VolumeGap.EqualWeightsFiveSweep

namespace VolumeGap

set_option maxRecDepth 100000

theorem fiveB_48 : allT sweepB 48 10 = true := by decide +kernel

end VolumeGap
