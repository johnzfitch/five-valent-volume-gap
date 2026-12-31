/-
The slice `j₁ = 5/2`, small legs: rows `49 ≤ a₂ ≤ 53` of the sweep `X`, checked by the kernel.
-/
import VolumeGap.EqualWeightsFiveSweep

namespace VolumeGap

set_option maxRecDepth 100000

theorem fiveX_49 : allT sweepX 49 5 = true := by decide +kernel

end VolumeGap
