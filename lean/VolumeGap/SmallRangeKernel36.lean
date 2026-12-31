/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 36.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k36_1 : block 24 7 0 2 3 22 4 = true := by decide +kernel
theorem k36_2 : block 24 7 0 2 3 26 4 = true := by decide +kernel
theorem k36_3 : block 24 7 0 2 3 30 9 = true := by decide +kernel
theorem k36_4 : block 24 7 0 5 3 5 10 = true := by decide +kernel
theorem k36_5 : block 24 7 0 5 3 15 4 = true := by decide +kernel
theorem k36_6 : block 24 7 0 5 3 19 3 = true := by decide +kernel
theorem k36_7 : block 24 7 0 5 3 22 3 = true := by decide +kernel
theorem k36_8 : block 24 7 0 5 3 25 2 = true := by decide +kernel
theorem k36_9 : block 24 7 0 5 3 27 3 = true := by decide +kernel
theorem k36_10 : block 24 7 0 5 3 30 3 = true := by decide +kernel
theorem k36_11 : block 24 7 0 5 3 33 6 = true := by decide +kernel
theorem k36_12 : block 24 7 0 8 3 8 8 = true := by decide +kernel
theorem k36_13 : block 24 7 0 8 3 16 3 = true := by decide +kernel
theorem k36_14 : block 24 7 0 8 3 19 5 = true := by decide +kernel
theorem k36_15 : block 24 7 0 8 3 24 4 = true := by decide +kernel
theorem k36_16 : block 24 7 0 8 3 28 4 = true := by decide +kernel
theorem k36_17 : block 24 7 0 8 3 32 3 = true := by decide +kernel
theorem k36_18 : block 24 7 0 8 3 35 4 = true := by decide +kernel
theorem k36_19 : block 24 7 0 11 3 11 9 = true := by decide +kernel
theorem k36_20 : block 24 7 0 11 3 20 4 = true := by decide +kernel
theorem k36_21 : block 24 7 0 11 3 24 3 = true := by decide +kernel
theorem k36_22 : block 24 7 0 11 3 27 3 = true := by decide +kernel
theorem k36_23 : block 24 7 0 11 3 30 4 = true := by decide +kernel
theorem k36_24 : block 24 7 0 11 3 34 5 = true := by decide +kernel
theorem k36_25 : block 24 7 0 14 2 14 10 = true := by decide +kernel
theorem k36_26 : block 24 7 0 14 2 24 5 = true := by decide +kernel
theorem k36_27 : block 24 7 0 14 2 29 6 = true := by decide +kernel
theorem k36_28 : block 24 7 0 14 2 35 4 = true := by decide +kernel

/-- The blocks of `S = 24` in this part. -/
def l36_24 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 3, 22, 4), (0, 2, 3, 26, 4), (0, 2, 3, 30, 9), (0, 5, 3, 5, 10), (0, 5, 3, 15, 4), (0, 5, 3, 19, 3),
   (0, 5, 3, 22, 3), (0, 5, 3, 25, 2), (0, 5, 3, 27, 3), (0, 5, 3, 30, 3), (0, 5, 3, 33, 6), (0, 8, 3, 8, 8),
   (0, 8, 3, 16, 3), (0, 8, 3, 19, 5), (0, 8, 3, 24, 4), (0, 8, 3, 28, 4), (0, 8, 3, 32, 3), (0, 8, 3, 35, 4),
   (0, 11, 3, 11, 9), (0, 11, 3, 20, 4), (0, 11, 3, 24, 3), (0, 11, 3, 27, 3), (0, 11, 3, 30, 4), (0, 11, 3, 34, 5),
   (0, 14, 2, 14, 10), (0, 14, 2, 24, 5), (0, 14, 2, 29, 6), (0, 14, 2, 35, 4)]

theorem o36_24 : Ok 24 7 l36_24 :=
  .cons k36_1 <| .cons k36_2 <| .cons k36_3 <| .cons k36_4 <| .cons k36_5 <| .cons k36_6 <| .cons k36_7 <|
  .cons k36_8 <| .cons k36_9 <| .cons k36_10 <| .cons k36_11 <| .cons k36_12 <| .cons k36_13 <| .cons k36_14 <|
  .cons k36_15 <| .cons k36_16 <| .cons k36_17 <| .cons k36_18 <| .cons k36_19 <| .cons k36_20 <| .cons k36_21 <|
  .cons k36_22 <| .cons k36_23 <| .cons k36_24 <| .cons k36_25 <| .cons k36_26 <| .cons k36_27 <| .cons k36_28 <|
  .nil

end VolumeGap.SmallRange
