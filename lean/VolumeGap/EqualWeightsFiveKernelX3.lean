/-
The slice `j₁ = 5/2`, small legs: rows `45 ≤ a₂ ≤ 48` of the sweep `X`, checked by the kernel.
-/
import VolumeGap.EqualWeightsFiveSweep

namespace VolumeGap

set_option maxRecDepth 100000

theorem fiveX_45 : allT sweepX 45 4 = true := by decide +kernel

end VolumeGap
