/-
The slice `j₁ = 5/2`, small legs: rows `54 ≤ a₂ ≤ 58` of the sweep `X`, checked by the kernel.
-/
import VolumeGap.EqualWeightsFiveSweep

namespace VolumeGap

set_option maxRecDepth 100000

theorem fiveX_54 : allT sweepX 54 5 = true := by decide +kernel

end VolumeGap
