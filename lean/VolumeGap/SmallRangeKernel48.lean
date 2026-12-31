/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 48.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k48_1 : block 28 7 0 2 3 2 15 = true := by decide +kernel
theorem k48_2 : block 28 7 0 2 3 17 5 = true := by decide +kernel
theorem k48_3 : block 28 7 0 2 3 22 4 = true := by decide +kernel
theorem k48_4 : block 28 7 0 2 3 26 3 = true := by decide +kernel
theorem k48_5 : block 28 7 0 2 3 29 4 = true := by decide +kernel
theorem k48_6 : block 28 7 0 2 3 33 6 = true := by decide +kernel
theorem k48_7 : block 28 7 0 5 4 5 9 = true := by decide +kernel
theorem k48_8 : block 28 7 0 5 4 14 3 = true := by decide +kernel
theorem k48_9 : block 28 7 0 5 4 17 2 = true := by decide +kernel
theorem k48_10 : block 28 7 0 5 4 19 2 = true := by decide +kernel
theorem k48_11 : block 28 7 0 5 4 21 3 = true := by decide +kernel
theorem k48_12 : block 28 7 0 5 4 24 2 = true := by decide +kernel
theorem k48_13 : block 28 7 0 5 4 26 1 = true := by decide +kernel
theorem k48_14 : block 28 7 0 5 4 27 3 = true := by decide +kernel
theorem k48_15 : block 28 7 0 5 4 30 3 = true := by decide +kernel
theorem k48_16 : block 28 7 0 5 4 33 2 = true := by decide +kernel
theorem k48_17 : block 28 7 0 5 4 35 4 = true := by decide +kernel
theorem k48_18 : block 28 7 0 9 2 9 8 = true := by decide +kernel
theorem k48_19 : block 28 7 0 9 2 17 4 = true := by decide +kernel
theorem k48_20 : block 28 7 0 9 2 21 5 = true := by decide +kernel
theorem k48_21 : block 28 7 0 9 2 26 2 = true := by decide +kernel
theorem k48_22 : block 28 7 0 9 2 28 3 = true := by decide +kernel
theorem k48_23 : block 28 7 0 9 2 31 8 = true := by decide +kernel
theorem k48_24 : block 28 7 0 11 3 11 8 = true := by decide +kernel
theorem k48_25 : block 28 7 0 11 3 19 4 = true := by decide +kernel
theorem k48_26 : block 28 7 0 11 3 23 3 = true := by decide +kernel
theorem k48_27 : block 28 7 0 11 3 26 3 = true := by decide +kernel

/-- The blocks of `S = 28` in this part. -/
def l48_28 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 3, 2, 15), (0, 2, 3, 17, 5), (0, 2, 3, 22, 4), (0, 2, 3, 26, 3), (0, 2, 3, 29, 4), (0, 2, 3, 33, 6),
   (0, 5, 4, 5, 9), (0, 5, 4, 14, 3), (0, 5, 4, 17, 2), (0, 5, 4, 19, 2), (0, 5, 4, 21, 3), (0, 5, 4, 24, 2),
   (0, 5, 4, 26, 1), (0, 5, 4, 27, 3), (0, 5, 4, 30, 3), (0, 5, 4, 33, 2), (0, 5, 4, 35, 4), (0, 9, 2, 9, 8),
   (0, 9, 2, 17, 4), (0, 9, 2, 21, 5), (0, 9, 2, 26, 2), (0, 9, 2, 28, 3), (0, 9, 2, 31, 8), (0, 11, 3, 11, 8),
   (0, 11, 3, 19, 4), (0, 11, 3, 23, 3), (0, 11, 3, 26, 3)]

theorem o48_28 : Ok 28 7 l48_28 :=
  .cons k48_1 <| .cons k48_2 <| .cons k48_3 <| .cons k48_4 <| .cons k48_5 <| .cons k48_6 <| .cons k48_7 <|
  .cons k48_8 <| .cons k48_9 <| .cons k48_10 <| .cons k48_11 <| .cons k48_12 <| .cons k48_13 <| .cons k48_14 <|
  .cons k48_15 <| .cons k48_16 <| .cons k48_17 <| .cons k48_18 <| .cons k48_19 <| .cons k48_20 <| .cons k48_21 <|
  .cons k48_22 <| .cons k48_23 <| .cons k48_24 <| .cons k48_25 <| .cons k48_26 <| .cons k48_27 <| .nil

end VolumeGap.SmallRange
