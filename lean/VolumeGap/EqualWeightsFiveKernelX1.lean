/-
The slice `j₁ = 5/2`, small legs: rows `1 ≤ a₂ ≤ 37` of the sweep `X`, checked by the kernel.
-/
import VolumeGap.EqualWeightsFiveSweep

namespace VolumeGap

set_option maxRecDepth 100000

theorem fiveX_1 : allT sweepX 1 37 = true := by decide +kernel

end VolumeGap
