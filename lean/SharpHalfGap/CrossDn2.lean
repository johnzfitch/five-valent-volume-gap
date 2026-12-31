import SharpHalfGap.CrossCode

/-
"The Sharp Five-Valent Gap at Common Spin One Half", Proposition A.1, the levels `10727 < M ≤ 10788`:
28 blocks, 199591 steps of the program, evaluated by the kernel.
-/

namespace SharpHalfGap

set_option maxHeartbeats 800000 in
theorem crossDn2 : dnRun 10727 10448935713702822
  [(1, 2000), (1, 2000), (1, 2000), (1, 2000), (1, 1000), (1, 1000), (1, 1000), (1, 1000),
   (1, 1000), (1, 1000), (1, 1000), (1, 1000), (1, 1000), (1, 1000), (1, 1000), (1, 1000),
   (1, 1000), (1, 1000), (1, 1000), (1, 1000), (1, 1000), (2, 2000), (2, 2000), (2, 2000),
   (2, 2000), (2, 2000), (1, 500), (1, 500)]
    10788 10455320103950350 = true := by
  decide +kernel

end SharpHalfGap
