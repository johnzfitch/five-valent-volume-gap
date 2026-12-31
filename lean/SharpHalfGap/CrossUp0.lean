import SharpHalfGap.CrossCode

/-
"The Sharp Five-Valent Gap at Common Spin One Half", Proposition A.1, the levels `10844 ≤ M < 10871`:
27 blocks, 197206 steps of the program, evaluated by the kernel.
-/

namespace SharpHalfGap

set_option maxHeartbeats 800000 in
theorem crossUp0 : upRun 10871 10463949317706699
  [(0, 100000), (0, 2000), (0, 2000), (0, 2000), (0, 2000), (0, 2000), (0, 2000), (0, 2000),
   (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000),
   (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000), (0, 1000),
   (0, 1000), (0, 1000), (0, 1000)]
    10844 10461149473071299 = true := by
  decide +kernel

end SharpHalfGap
