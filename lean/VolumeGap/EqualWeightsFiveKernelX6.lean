/-
The slice `j₁ = 5/2`, small legs: rows `59 ≤ a₂ ≤ 70` of the sweep `X`, checked by the kernel.
-/
import VolumeGap.EqualWeightsFiveSweep

namespace VolumeGap

set_option maxRecDepth 100000

theorem fiveX_59 : allT sweepX 59 12 = true := by decide +kernel

end VolumeGap
