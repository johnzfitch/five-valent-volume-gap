/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 39.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k39_1 : block 25 7 0 14 2 19 3 = true := by decide +kernel
theorem k39_2 : block 25 7 0 14 2 22 2 = true := by decide +kernel
theorem k39_3 : block 25 7 0 14 2 24 2 = true := by decide +kernel
theorem k39_4 : block 25 7 0 14 2 26 2 = true := by decide +kernel
theorem k39_5 : block 25 7 0 14 2 28 2 = true := by decide +kernel
theorem k39_6 : block 25 7 0 14 2 30 2 = true := by decide +kernel
theorem k39_7 : block 25 7 0 14 2 32 3 = true := by decide +kernel
theorem k39_8 : block 25 7 0 14 2 35 4 = true := by decide +kernel
theorem k39_9 : block 25 7 0 16 2 16 4 = true := by decide +kernel
theorem k39_10 : block 25 7 0 16 2 20 2 = true := by decide +kernel
theorem k39_11 : block 25 7 0 16 2 22 2 = true := by decide +kernel
theorem k39_12 : block 25 7 0 16 2 24 2 = true := by decide +kernel
theorem k39_13 : block 25 7 0 16 2 26 2 = true := by decide +kernel
theorem k39_14 : block 25 7 0 16 2 28 2 = true := by decide +kernel
theorem k39_15 : block 25 7 0 16 2 30 2 = true := by decide +kernel
theorem k39_16 : block 25 7 0 16 2 32 3 = true := by decide +kernel
theorem k39_17 : block 25 7 0 16 2 35 4 = true := by decide +kernel
theorem k39_18 : block 25 7 0 18 1 18 5 = true := by decide +kernel
theorem k39_19 : block 25 7 0 18 1 23 4 = true := by decide +kernel
theorem k39_20 : block 25 7 0 18 1 27 4 = true := by decide +kernel
theorem k39_21 : block 25 7 0 18 1 31 8 = true := by decide +kernel
theorem k39_22 : block 25 7 0 19 2 19 3 = true := by decide +kernel
theorem k39_23 : block 25 7 0 19 2 22 2 = true := by decide +kernel
theorem k39_24 : block 25 7 0 19 2 24 2 = true := by decide +kernel
theorem k39_25 : block 25 7 0 19 2 26 2 = true := by decide +kernel
theorem k39_26 : block 25 7 0 19 2 28 2 = true := by decide +kernel
theorem k39_27 : block 25 7 0 19 2 30 2 = true := by decide +kernel
theorem k39_28 : block 25 7 0 19 2 32 3 = true := by decide +kernel
theorem k39_29 : block 25 7 0 19 2 35 4 = true := by decide +kernel

/-- The blocks of `S = 25` in this part. -/
def l39_25 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 14, 2, 19, 3), (0, 14, 2, 22, 2), (0, 14, 2, 24, 2), (0, 14, 2, 26, 2), (0, 14, 2, 28, 2), (0, 14, 2, 30, 2),
   (0, 14, 2, 32, 3), (0, 14, 2, 35, 4), (0, 16, 2, 16, 4), (0, 16, 2, 20, 2), (0, 16, 2, 22, 2), (0, 16, 2, 24, 2),
   (0, 16, 2, 26, 2), (0, 16, 2, 28, 2), (0, 16, 2, 30, 2), (0, 16, 2, 32, 3), (0, 16, 2, 35, 4), (0, 18, 1, 18, 5),
   (0, 18, 1, 23, 4), (0, 18, 1, 27, 4), (0, 18, 1, 31, 8), (0, 19, 2, 19, 3), (0, 19, 2, 22, 2), (0, 19, 2, 24, 2),
   (0, 19, 2, 26, 2), (0, 19, 2, 28, 2), (0, 19, 2, 30, 2), (0, 19, 2, 32, 3), (0, 19, 2, 35, 4)]

theorem o39_25 : Ok 25 7 l39_25 :=
  .cons k39_1 <| .cons k39_2 <| .cons k39_3 <| .cons k39_4 <| .cons k39_5 <| .cons k39_6 <| .cons k39_7 <|
  .cons k39_8 <| .cons k39_9 <| .cons k39_10 <| .cons k39_11 <| .cons k39_12 <| .cons k39_13 <| .cons k39_14 <|
  .cons k39_15 <| .cons k39_16 <| .cons k39_17 <| .cons k39_18 <| .cons k39_19 <| .cons k39_20 <| .cons k39_21 <|
  .cons k39_22 <| .cons k39_23 <| .cons k39_24 <| .cons k39_25 <| .cons k39_26 <| .cons k39_27 <| .cons k39_28 <|
  .cons k39_29 <| .nil

end VolumeGap.SmallRange
