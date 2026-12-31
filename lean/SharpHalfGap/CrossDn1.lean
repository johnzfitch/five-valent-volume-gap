import SharpHalfGap.CrossCode

/-
"The Sharp Five-Valent Gap at Common Spin One Half", Proposition A.1, the levels `10788 < M ≤ 10821`:
29 blocks, 197136 steps of the program, evaluated by the kernel.
-/

namespace SharpHalfGap

set_option maxHeartbeats 800000 in
theorem crossDn1 : dnRun 10788 10455320103950350
  [(0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000),
   (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000),
   (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000),
   (0, 1000), (1, 100000), (1, 2000), (1, 2000), (1, 2000)]
    10821 10458758923494375 = true := by
  decide +kernel

end SharpHalfGap
