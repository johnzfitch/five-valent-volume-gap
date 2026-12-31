/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 47.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k47_1 : block 27 7 1 9 4 9 15 = true := by decide +kernel
theorem k47_2 : block 27 7 1 9 4 24 4 = true := by decide +kernel
theorem k47_3 : block 27 7 1 9 4 28 11 = true := by decide +kernel
theorem k47_4 : block 27 7 1 13 3 13 8 = true := by decide +kernel
theorem k47_5 : block 27 7 1 13 3 21 3 = true := by decide +kernel
theorem k47_6 : block 27 7 1 13 3 24 4 = true := by decide +kernel
theorem k47_7 : block 27 7 1 13 3 28 11 = true := by decide +kernel
theorem k47_8 : block 27 7 1 16 3 16 5 = true := by decide +kernel
theorem k47_9 : block 27 7 1 16 3 21 2 = true := by decide +kernel
theorem k47_10 : block 27 7 1 16 3 23 2 = true := by decide +kernel
theorem k47_11 : block 27 7 1 16 3 25 4 = true := by decide +kernel
theorem k47_12 : block 27 7 1 16 3 29 10 = true := by decide +kernel
theorem k47_13 : block 27 7 1 19 3 19 3 = true := by decide +kernel
theorem k47_14 : block 27 7 1 19 3 22 2 = true := by decide +kernel
theorem k47_15 : block 27 7 1 19 3 24 2 = true := by decide +kernel
theorem k47_16 : block 27 7 1 19 3 26 3 = true := by decide +kernel
theorem k47_17 : block 27 7 1 19 3 29 10 = true := by decide +kernel
theorem k47_18 : block 27 7 1 22 3 22 4 = true := by decide +kernel
theorem k47_19 : block 27 7 1 22 3 26 3 = true := by decide +kernel
theorem k47_20 : block 27 7 1 22 3 29 10 = true := by decide +kernel
theorem k47_21 : block 27 7 1 25 3 25 5 = true := by decide +kernel
theorem k47_22 : block 27 7 1 25 3 30 9 = true := by decide +kernel
theorem k47_23 : block 27 7 1 28 3 28 11 = true := by decide +kernel
theorem k47_24 : block 27 7 1 31 8 31 8 = true := by decide +kernel

/-- The blocks of `S = 27` in this part. -/
def l47_27 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 9, 4, 9, 15), (1, 9, 4, 24, 4), (1, 9, 4, 28, 11), (1, 13, 3, 13, 8), (1, 13, 3, 21, 3), (1, 13, 3, 24, 4),
   (1, 13, 3, 28, 11), (1, 16, 3, 16, 5), (1, 16, 3, 21, 2), (1, 16, 3, 23, 2), (1, 16, 3, 25, 4),
   (1, 16, 3, 29, 10), (1, 19, 3, 19, 3), (1, 19, 3, 22, 2), (1, 19, 3, 24, 2), (1, 19, 3, 26, 3),
   (1, 19, 3, 29, 10), (1, 22, 3, 22, 4), (1, 22, 3, 26, 3), (1, 22, 3, 29, 10), (1, 25, 3, 25, 5),
   (1, 25, 3, 30, 9), (1, 28, 3, 28, 11), (1, 31, 8, 31, 8)]

theorem o47_27 : Ok 27 7 l47_27 :=
  .cons k47_1 <| .cons k47_2 <| .cons k47_3 <| .cons k47_4 <| .cons k47_5 <| .cons k47_6 <| .cons k47_7 <|
  .cons k47_8 <| .cons k47_9 <| .cons k47_10 <| .cons k47_11 <| .cons k47_12 <| .cons k47_13 <| .cons k47_14 <|
  .cons k47_15 <| .cons k47_16 <| .cons k47_17 <| .cons k47_18 <| .cons k47_19 <| .cons k47_20 <| .cons k47_21 <|
  .cons k47_22 <| .cons k47_23 <| .cons k47_24 <| .nil

end VolumeGap.SmallRange
