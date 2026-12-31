/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 58.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k58_1 : block 31 8 0 14 2 28 2 = true := by decide +kernel
theorem k58_2 : block 31 8 0 14 2 30 2 = true := by decide +kernel
theorem k58_3 : block 31 8 0 14 2 32 2 = true := by decide +kernel
theorem k58_4 : block 31 8 0 14 2 34 5 = true := by decide +kernel
theorem k58_5 : block 31 8 0 16 2 16 5 = true := by decide +kernel
theorem k58_6 : block 31 8 0 16 2 21 2 = true := by decide +kernel
theorem k58_7 : block 31 8 0 16 2 23 2 = true := by decide +kernel
theorem k58_8 : block 31 8 0 16 2 25 2 = true := by decide +kernel
theorem k58_9 : block 31 8 0 16 2 27 1 = true := by decide +kernel
theorem k58_10 : block 31 8 0 16 2 28 1 = true := by decide +kernel
theorem k58_11 : block 31 8 0 16 2 29 1 = true := by decide +kernel
theorem k58_12 : block 31 8 0 16 2 30 2 = true := by decide +kernel
theorem k58_13 : block 31 8 0 16 2 32 2 = true := by decide +kernel
theorem k58_14 : block 31 8 0 16 2 34 5 = true := by decide +kernel
theorem k58_15 : block 31 8 0 18 1 18 5 = true := by decide +kernel
theorem k58_16 : block 31 8 0 18 1 23 4 = true := by decide +kernel
theorem k58_17 : block 31 8 0 18 1 27 3 = true := by decide +kernel
theorem k58_18 : block 31 8 0 18 1 30 4 = true := by decide +kernel
theorem k58_19 : block 31 8 0 18 1 34 5 = true := by decide +kernel
theorem k58_20 : block 31 8 0 19 1 19 5 = true := by decide +kernel
theorem k58_21 : block 31 8 0 19 1 24 3 = true := by decide +kernel
theorem k58_22 : block 31 8 0 19 1 27 3 = true := by decide +kernel
theorem k58_23 : block 31 8 0 19 1 30 4 = true := by decide +kernel
theorem k58_24 : block 31 8 0 19 1 34 5 = true := by decide +kernel
theorem k58_25 : block 31 8 0 20 1 20 5 = true := by decide +kernel
theorem k58_26 : block 31 8 0 20 1 25 3 = true := by decide +kernel
theorem k58_27 : block 31 8 0 20 1 28 3 = true := by decide +kernel
theorem k58_28 : block 31 8 0 20 1 31 4 = true := by decide +kernel
theorem k58_29 : block 31 8 0 20 1 35 4 = true := by decide +kernel
theorem k58_30 : block 31 8 0 21 1 21 5 = true := by decide +kernel
theorem k58_31 : block 31 8 0 21 1 26 3 = true := by decide +kernel

/-- The blocks of `S = 31` in this part. -/
def l58_31 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 14, 2, 28, 2), (0, 14, 2, 30, 2), (0, 14, 2, 32, 2), (0, 14, 2, 34, 5), (0, 16, 2, 16, 5), (0, 16, 2, 21, 2),
   (0, 16, 2, 23, 2), (0, 16, 2, 25, 2), (0, 16, 2, 27, 1), (0, 16, 2, 28, 1), (0, 16, 2, 29, 1), (0, 16, 2, 30, 2),
   (0, 16, 2, 32, 2), (0, 16, 2, 34, 5), (0, 18, 1, 18, 5), (0, 18, 1, 23, 4), (0, 18, 1, 27, 3), (0, 18, 1, 30, 4),
   (0, 18, 1, 34, 5), (0, 19, 1, 19, 5), (0, 19, 1, 24, 3), (0, 19, 1, 27, 3), (0, 19, 1, 30, 4), (0, 19, 1, 34, 5),
   (0, 20, 1, 20, 5), (0, 20, 1, 25, 3), (0, 20, 1, 28, 3), (0, 20, 1, 31, 4), (0, 20, 1, 35, 4), (0, 21, 1, 21, 5),
   (0, 21, 1, 26, 3)]

theorem o58_31 : Ok 31 8 l58_31 :=
  .cons k58_1 <| .cons k58_2 <| .cons k58_3 <| .cons k58_4 <| .cons k58_5 <| .cons k58_6 <| .cons k58_7 <|
  .cons k58_8 <| .cons k58_9 <| .cons k58_10 <| .cons k58_11 <| .cons k58_12 <| .cons k58_13 <| .cons k58_14 <|
  .cons k58_15 <| .cons k58_16 <| .cons k58_17 <| .cons k58_18 <| .cons k58_19 <| .cons k58_20 <| .cons k58_21 <|
  .cons k58_22 <| .cons k58_23 <| .cons k58_24 <| .cons k58_25 <| .cons k58_26 <| .cons k58_27 <| .cons k58_28 <|
  .cons k58_29 <| .cons k58_30 <| .cons k58_31 <| .nil

end VolumeGap.SmallRange
