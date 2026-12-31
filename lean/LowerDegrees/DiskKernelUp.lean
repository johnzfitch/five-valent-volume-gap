/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the upper certificate, one evaluation by the kernel:
`V ≤ 2.4806` and `E ≤ 25000^{-2}` in the scales of `upAll_sound`.
-/
import LowerDegrees.DiskCode
import LowerDegrees.DiskTab

namespace LowerDegrees.Disk

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

theorem upperRun : upAll (2 ^ 160) (2 ^ 36) (2 ^ 30) 1280 tTab (24806 * 2 ^ 132 / 10000) (2 ^ 204 / 25000 ^ 2) = true := by
  decide +kernel

end LowerDegrees.Disk
