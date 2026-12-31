/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the rows of the lower certificate, part 2 of 3
(generated). Each statement is one evaluation by the kernel.
-/
import LowerDegrees.DiskCode
import LowerDegrees.DiskTab

namespace LowerDegrees.Disk

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

theorem low7 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 3583
    3503394144928179635588807530664183415537358 = true := by decide +kernel
theorem low8 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 4095
    2630886173316032230712761735052764042518406 = true := by decide +kernel
theorem low9 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 4607
    2048222516180758710943120091887881487574995 = true := by decide +kernel
theorem low10 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 5119
    1639823069226156608457657923929105199347095 = true := by decide +kernel
theorem low11 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 5631
    1342496128195992276695678994377233620380455 = true := by decide +kernel
theorem low12 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 6143
    1119312124347038054452098087665421625772851 = true := by decide +kernel

end LowerDegrees.Disk
