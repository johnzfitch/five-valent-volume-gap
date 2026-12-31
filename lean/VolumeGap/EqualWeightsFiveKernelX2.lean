/-
The slice `j₁ = 5/2`, small legs: rows `38 ≤ a₂ ≤ 44` of the sweep `X`, checked by the kernel.
-/
import VolumeGap.EqualWeightsFiveSweep

namespace VolumeGap

set_option maxRecDepth 100000

theorem fiveX_38 : allT sweepX 38 7 = true := by decide +kernel

end VolumeGap
