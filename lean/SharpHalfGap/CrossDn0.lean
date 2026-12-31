import SharpHalfGap.CrossCode

/-
"The Sharp Five-Valent Gap at Common Spin One Half", Proposition A.1, the levels `10821 < M ≤ 10843`:
22 blocks, 195991 steps of the program, evaluated by the kernel.
-/

namespace SharpHalfGap

set_option maxHeartbeats 800000 in
theorem crossDn0 : dnRun 10821 10458758923494375
  [(0, 100000), (0, 100000), (0, 100000), (0, 2000), (0, 2000), (0, 2000), (0, 2000), (0, 2000),
   (0, 2000), (0, 2000), (0, 2000), (0, 2000), (0, 2000), (0, 2000), (0, 2000), (0, 2000),
   (0, 2000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000)]
    10843 10461045648609544 = true := by
  decide +kernel

end SharpHalfGap
