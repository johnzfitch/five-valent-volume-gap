/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 10.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k10_1 : block 13 6 0 9 3 34 5 = true := by decide +kernel
theorem k10_2 : block 13 6 0 12 2 12 8 = true := by decide +kernel
theorem k10_3 : block 13 6 0 12 2 20 5 = true := by decide +kernel
theorem k10_4 : block 13 6 0 12 2 25 5 = true := by decide +kernel
theorem k10_5 : block 13 6 0 12 2 30 9 = true := by decide +kernel
theorem k10_6 : block 13 6 0 14 3 14 5 = true := by decide +kernel
theorem k10_7 : block 13 6 0 14 3 19 3 = true := by decide +kernel
theorem k10_8 : block 13 6 0 14 3 22 3 = true := by decide +kernel
theorem k10_9 : block 13 6 0 14 3 25 3 = true := by decide +kernel
theorem k10_10 : block 13 6 0 14 3 28 4 = true := by decide +kernel
theorem k10_11 : block 13 6 0 14 3 32 7 = true := by decide +kernel
theorem k10_12 : block 13 6 0 17 3 17 5 = true := by decide +kernel
theorem k10_13 : block 13 6 0 17 3 22 3 = true := by decide +kernel
theorem k10_14 : block 13 6 0 17 3 25 3 = true := by decide +kernel
theorem k10_15 : block 13 6 0 17 3 28 4 = true := by decide +kernel
theorem k10_16 : block 13 6 0 17 3 32 7 = true := by decide +kernel
theorem k10_17 : block 13 6 0 20 2 20 7 = true := by decide +kernel
theorem k10_18 : block 13 6 0 20 2 27 6 = true := by decide +kernel
theorem k10_19 : block 13 6 0 20 2 33 6 = true := by decide +kernel
theorem k10_20 : block 13 6 0 22 3 22 6 = true := by decide +kernel
theorem k10_21 : block 13 6 0 22 3 28 4 = true := by decide +kernel
theorem k10_22 : block 13 6 0 22 3 32 7 = true := by decide +kernel
theorem k10_23 : block 13 6 0 25 3 25 7 = true := by decide +kernel

/-- The blocks of `S = 13` in this part. -/
def l10_13 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 9, 3, 34, 5), (0, 12, 2, 12, 8), (0, 12, 2, 20, 5), (0, 12, 2, 25, 5), (0, 12, 2, 30, 9), (0, 14, 3, 14, 5),
   (0, 14, 3, 19, 3), (0, 14, 3, 22, 3), (0, 14, 3, 25, 3), (0, 14, 3, 28, 4), (0, 14, 3, 32, 7), (0, 17, 3, 17, 5),
   (0, 17, 3, 22, 3), (0, 17, 3, 25, 3), (0, 17, 3, 28, 4), (0, 17, 3, 32, 7), (0, 20, 2, 20, 7), (0, 20, 2, 27, 6),
   (0, 20, 2, 33, 6), (0, 22, 3, 22, 6), (0, 22, 3, 28, 4), (0, 22, 3, 32, 7), (0, 25, 3, 25, 7)]

theorem o10_13 : Ok 13 6 l10_13 :=
  .cons k10_1 <| .cons k10_2 <| .cons k10_3 <| .cons k10_4 <| .cons k10_5 <| .cons k10_6 <| .cons k10_7 <|
  .cons k10_8 <| .cons k10_9 <| .cons k10_10 <| .cons k10_11 <| .cons k10_12 <| .cons k10_13 <| .cons k10_14 <|
  .cons k10_15 <| .cons k10_16 <| .cons k10_17 <| .cons k10_18 <| .cons k10_19 <| .cons k10_20 <| .cons k10_21 <|
  .cons k10_22 <| .cons k10_23 <| .nil

end VolumeGap.SmallRange
