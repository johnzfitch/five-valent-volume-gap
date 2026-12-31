import SharpHalfGap.CrossCode

/-
"The Sharp Five-Valent Gap at Common Spin One Half", Proposition A.1, the levels `10580 < M ≤ 10727`:
50 blocks, 197041 steps of the program, evaluated by the kernel.
-/

namespace SharpHalfGap

set_option maxHeartbeats 800000 in
theorem crossDn3 : dnRun 10580 10433399982632487
  [(1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500),
   (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500),
   (1, 500), (1, 500), (3, 1000), (2, 500), (2, 500), (2, 500), (2, 500), (2, 500), (2, 500),
   (2, 500), (2, 500), (2, 500), (2, 500), (2, 500), (2, 500), (2, 500), (2, 500), (2, 500),
   (3, 500), (3, 500), (3, 500), (3, 500), (3, 500), (3, 500), (3, 500), (3, 500), (3, 500),
   (3, 500), (3, 500), (3, 500), (4, 500), (4, 500)]
    10727 10448935713702822 = true := by
  decide +kernel

end SharpHalfGap
