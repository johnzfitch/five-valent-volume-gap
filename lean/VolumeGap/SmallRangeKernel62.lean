/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 62.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k62_1 : block 32 8 0 13 2 13 9 = true := by decide +kernel
theorem k62_2 : block 32 8 0 13 2 22 4 = true := by decide +kernel
theorem k62_3 : block 32 8 0 13 2 26 3 = true := by decide +kernel
theorem k62_4 : block 32 8 0 13 2 29 4 = true := by decide +kernel
theorem k62_5 : block 32 8 0 13 2 33 6 = true := by decide +kernel
theorem k62_6 : block 32 8 0 15 2 15 8 = true := by decide +kernel
theorem k62_7 : block 32 8 0 15 2 23 4 = true := by decide +kernel
theorem k62_8 : block 32 8 0 15 2 27 3 = true := by decide +kernel
theorem k62_9 : block 32 8 0 15 2 30 4 = true := by decide +kernel
theorem k62_10 : block 32 8 0 15 2 34 5 = true := by decide +kernel
theorem k62_11 : block 32 8 0 17 2 17 7 = true := by decide +kernel
theorem k62_12 : block 32 8 0 17 2 24 4 = true := by decide +kernel
theorem k62_13 : block 32 8 0 17 2 28 3 = true := by decide +kernel
theorem k62_14 : block 32 8 0 17 2 31 4 = true := by decide +kernel
theorem k62_15 : block 32 8 0 17 2 35 4 = true := by decide +kernel
theorem k62_16 : block 32 8 0 19 2 19 7 = true := by decide +kernel
theorem k62_17 : block 32 8 0 19 2 26 4 = true := by decide +kernel
theorem k62_18 : block 32 8 0 19 2 30 4 = true := by decide +kernel
theorem k62_19 : block 32 8 0 19 2 34 5 = true := by decide +kernel
theorem k62_20 : block 32 8 0 21 2 21 7 = true := by decide +kernel
theorem k62_21 : block 32 8 0 21 2 28 4 = true := by decide +kernel
theorem k62_22 : block 32 8 0 21 2 32 5 = true := by decide +kernel
theorem k62_23 : block 32 8 0 21 2 37 2 = true := by decide +kernel
theorem k62_24 : block 32 8 0 23 2 23 7 = true := by decide +kernel
theorem k62_25 : block 32 8 0 23 2 30 4 = true := by decide +kernel
theorem k62_26 : block 32 8 0 23 2 34 5 = true := by decide +kernel
theorem k62_27 : block 32 8 0 25 3 25 6 = true := by decide +kernel
theorem k62_28 : block 32 8 0 25 3 31 4 = true := by decide +kernel

/-- The blocks of `S = 32` in this part. -/
def l62_32 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 13, 2, 13, 9), (0, 13, 2, 22, 4), (0, 13, 2, 26, 3), (0, 13, 2, 29, 4), (0, 13, 2, 33, 6), (0, 15, 2, 15, 8),
   (0, 15, 2, 23, 4), (0, 15, 2, 27, 3), (0, 15, 2, 30, 4), (0, 15, 2, 34, 5), (0, 17, 2, 17, 7), (0, 17, 2, 24, 4),
   (0, 17, 2, 28, 3), (0, 17, 2, 31, 4), (0, 17, 2, 35, 4), (0, 19, 2, 19, 7), (0, 19, 2, 26, 4), (0, 19, 2, 30, 4),
   (0, 19, 2, 34, 5), (0, 21, 2, 21, 7), (0, 21, 2, 28, 4), (0, 21, 2, 32, 5), (0, 21, 2, 37, 2), (0, 23, 2, 23, 7),
   (0, 23, 2, 30, 4), (0, 23, 2, 34, 5), (0, 25, 3, 25, 6), (0, 25, 3, 31, 4)]

theorem o62_32 : Ok 32 8 l62_32 :=
  .cons k62_1 <| .cons k62_2 <| .cons k62_3 <| .cons k62_4 <| .cons k62_5 <| .cons k62_6 <| .cons k62_7 <|
  .cons k62_8 <| .cons k62_9 <| .cons k62_10 <| .cons k62_11 <| .cons k62_12 <| .cons k62_13 <| .cons k62_14 <|
  .cons k62_15 <| .cons k62_16 <| .cons k62_17 <| .cons k62_18 <| .cons k62_19 <| .cons k62_20 <| .cons k62_21 <|
  .cons k62_22 <| .cons k62_23 <| .cons k62_24 <| .cons k62_25 <| .cons k62_26 <| .cons k62_27 <| .cons k62_28 <| .nil

end VolumeGap.SmallRange
