/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 54.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k54_1 : block 29 8 1 20 2 24 4 = true := by decide +kernel
theorem k54_2 : block 29 8 1 20 2 28 11 = true := by decide +kernel
theorem k54_3 : block 29 8 1 22 2 22 4 = true := by decide +kernel
theorem k54_4 : block 29 8 1 22 2 26 5 = true := by decide +kernel
theorem k54_5 : block 29 8 1 22 2 31 8 = true := by decide +kernel
theorem k54_6 : block 29 8 1 24 3 24 4 = true := by decide +kernel
theorem k54_7 : block 29 8 1 24 3 28 5 = true := by decide +kernel
theorem k54_8 : block 29 8 1 24 3 33 6 = true := by decide +kernel
theorem k54_9 : block 29 8 1 27 4 27 5 = true := by decide +kernel
theorem k54_10 : block 29 8 1 27 4 32 7 = true := by decide +kernel
theorem k54_11 : block 29 8 1 31 8 31 8 = true := by decide +kernel
theorem k54_12 : block 30 8 0 2 4 2 13 = true := by decide +kernel
theorem k54_13 : block 30 8 0 2 4 15 4 = true := by decide +kernel
theorem k54_14 : block 30 8 0 2 4 19 3 = true := by decide +kernel
theorem k54_15 : block 30 8 0 2 4 22 2 = true := by decide +kernel
theorem k54_16 : block 30 8 0 2 4 24 3 = true := by decide +kernel
theorem k54_17 : block 30 8 0 2 4 27 2 = true := by decide +kernel
theorem k54_18 : block 30 8 0 2 4 29 2 = true := by decide +kernel
theorem k54_19 : block 30 8 0 2 4 31 3 = true := by decide +kernel
theorem k54_20 : block 30 8 0 2 4 34 5 = true := by decide +kernel
theorem k54_21 : block 30 8 0 6 3 6 12 = true := by decide +kernel
theorem k54_22 : block 30 8 0 6 3 18 4 = true := by decide +kernel
theorem k54_23 : block 30 8 0 6 3 22 2 = true := by decide +kernel
theorem k54_24 : block 30 8 0 6 3 24 2 = true := by decide +kernel
theorem k54_25 : block 30 8 0 6 3 26 3 = true := by decide +kernel
theorem k54_26 : block 30 8 0 6 3 29 2 = true := by decide +kernel
theorem k54_27 : block 30 8 0 6 3 31 2 = true := by decide +kernel
theorem k54_28 : block 30 8 0 6 3 33 6 = true := by decide +kernel

/-- The blocks of `S = 29` in this part. -/
def l54_29 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 20, 2, 24, 4), (1, 20, 2, 28, 11), (1, 22, 2, 22, 4), (1, 22, 2, 26, 5), (1, 22, 2, 31, 8),
   (1, 24, 3, 24, 4), (1, 24, 3, 28, 5), (1, 24, 3, 33, 6), (1, 27, 4, 27, 5), (1, 27, 4, 32, 7), (1, 31, 8, 31, 8)]

theorem o54_29 : Ok 29 8 l54_29 :=
  .cons k54_1 <| .cons k54_2 <| .cons k54_3 <| .cons k54_4 <| .cons k54_5 <| .cons k54_6 <| .cons k54_7 <|
  .cons k54_8 <| .cons k54_9 <| .cons k54_10 <| .cons k54_11 <| .nil

/-- The blocks of `S = 30` in this part. -/
def l54_30 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 13), (0, 2, 4, 15, 4), (0, 2, 4, 19, 3), (0, 2, 4, 22, 2), (0, 2, 4, 24, 3), (0, 2, 4, 27, 2),
   (0, 2, 4, 29, 2), (0, 2, 4, 31, 3), (0, 2, 4, 34, 5), (0, 6, 3, 6, 12), (0, 6, 3, 18, 4), (0, 6, 3, 22, 2),
   (0, 6, 3, 24, 2), (0, 6, 3, 26, 3), (0, 6, 3, 29, 2), (0, 6, 3, 31, 2), (0, 6, 3, 33, 6)]

theorem o54_30 : Ok 30 8 l54_30 :=
  .cons k54_12 <| .cons k54_13 <| .cons k54_14 <| .cons k54_15 <| .cons k54_16 <| .cons k54_17 <| .cons k54_18 <|
  .cons k54_19 <| .cons k54_20 <| .cons k54_21 <| .cons k54_22 <| .cons k54_23 <| .cons k54_24 <| .cons k54_25 <|
  .cons k54_26 <| .cons k54_27 <| .cons k54_28 <| .nil

end VolumeGap.SmallRange
