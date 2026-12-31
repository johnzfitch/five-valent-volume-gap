import SharpHalfGap.CrossCode

/-
"The Sharp Five-Valent Gap at Common Spin One Half", Proposition A.1, the levels `10920 ≤ M < 11048`:
49 blocks, 199564 steps of the program, evaluated by the kernel.
-/

namespace SharpHalfGap

set_option maxHeartbeats 800000 in
theorem crossUp2 : upRun 11048 10482133415013476
  [(1, 1000), (1, 1000), (1, 1000), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500),
   (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500),
   (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (1, 500), (2, 500),
   (2, 500), (2, 500), (2, 500), (2, 500), (2, 500), (2, 500), (2, 500), (2, 500), (2, 500),
   (2, 500), (2, 500), (2, 500), (2, 500), (2, 500), (2, 500), (3, 500), (3, 500), (3, 500),
   (3, 500), (3, 500), (3, 500), (3, 500)]
    10920 10469012801560541 = true := by
  decide +kernel

end SharpHalfGap
