/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the rows of the lower certificate, part 1 of 3
(generated). Each statement is one evaluation by the kernel.
-/
import LowerDegrees.DiskCode
import LowerDegrees.DiskTab

namespace LowerDegrees.Disk

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

theorem low1 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 511
    13982545927310773742240263856529340209496950982 = true := by decide +kernel
theorem low2 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 1023
    70846622714297731344005422124564926276515098 = true := by decide +kernel
theorem low3 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 1535
    24128674679514905554228488163991642661906930 = true := by decide +kernel
theorem low4 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 2047
    12158996903782982423899279366926085321922253 = true := by decide +kernel
theorem low5 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 2559
    7325516290109699128076684220904349011770499 = true := by decide +kernel
theorem low6 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 3071
    4896188835222949468947088078631934887295077 = true := by decide +kernel

end LowerDegrees.Disk
