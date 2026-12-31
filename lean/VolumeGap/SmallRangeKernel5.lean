/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 5.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k5_1 : block 9 5 1 7 5 7 11 = true := by decide +kernel
theorem k5_2 : block 9 5 1 7 5 18 21 = true := by decide +kernel
theorem k5_3 : block 9 5 1 12 5 12 9 = true := by decide +kernel
theorem k5_4 : block 9 5 1 12 5 21 18 = true := by decide +kernel
theorem k5_5 : block 9 5 1 17 7 17 8 = true := by decide +kernel
theorem k5_6 : block 9 5 1 17 7 25 14 = true := by decide +kernel
theorem k5_7 : block 9 5 1 24 15 24 15 = true := by decide +kernel
theorem k5_8 : block 10 5 0 2 6 2 23 = true := by decide +kernel
theorem k5_9 : block 10 5 0 2 6 25 14 = true := by decide +kernel
theorem k5_10 : block 10 5 0 8 4 8 18 = true := by decide +kernel
theorem k5_11 : block 10 5 0 8 4 26 13 = true := by decide +kernel
theorem k5_12 : block 10 5 0 12 4 12 16 = true := by decide +kernel
theorem k5_13 : block 10 5 0 12 4 28 11 = true := by decide +kernel
theorem k5_14 : block 10 5 0 16 5 16 13 = true := by decide +kernel
theorem k5_15 : block 10 5 0 16 5 29 10 = true := by decide +kernel

/-- The blocks of `S = 9` in this part. -/
def l5_9 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 7, 5, 7, 11), (1, 7, 5, 18, 21), (1, 12, 5, 12, 9), (1, 12, 5, 21, 18), (1, 17, 7, 17, 8),
   (1, 17, 7, 25, 14), (1, 24, 15, 24, 15)]

theorem o5_9 : Ok 9 5 l5_9 :=
  .cons k5_1 <| .cons k5_2 <| .cons k5_3 <| .cons k5_4 <| .cons k5_5 <| .cons k5_6 <| .cons k5_7 <| .nil

/-- The blocks of `S = 10` in this part. -/
def l5_10 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 6, 2, 23), (0, 2, 6, 25, 14), (0, 8, 4, 8, 18), (0, 8, 4, 26, 13), (0, 12, 4, 12, 16), (0, 12, 4, 28, 11),
   (0, 16, 5, 16, 13), (0, 16, 5, 29, 10)]

theorem o5_10 : Ok 10 5 l5_10 :=
  .cons k5_8 <| .cons k5_9 <| .cons k5_10 <| .cons k5_11 <| .cons k5_12 <| .cons k5_13 <| .cons k5_14 <|
  .cons k5_15 <| .nil

end VolumeGap.SmallRange
