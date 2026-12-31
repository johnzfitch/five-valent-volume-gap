/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the rows of the lower certificate, part 3 of 3
(generated). Each statement is one evaluation by the kernel.
-/
import LowerDegrees.DiskCode
import LowerDegrees.DiskTab

namespace LowerDegrees.Disk

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

theorem low13 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 6655
    947511538519932566614627152150443208348161 = true := by decide +kernel
theorem low14 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 7167
    812445425049056122743718395158773042829050 = true := by decide +kernel
theorem low15 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 7679
    704337841113315769837503008598386108985841 = true := by decide +kernel
theorem low16 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 512 8191
    616461987436837472710612826277527068574777 = true := by decide +kernel
theorem low17 : lowPiece (2 ^ 96) (2 ^ 44) yTab 192 1 8192
    1128780231597547886768710434903176981530 = true := by decide +kernel
theorem lowLast : lowPen (2 ^ 96) (2 ^ 44) yTab 192
    119452920963266578460410892148070417283901531954 = true := by decide +kernel

end LowerDegrees.Disk
