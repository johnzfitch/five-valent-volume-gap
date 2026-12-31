/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 28.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k28_1 : block 21 7 0 14 2 30 3 = true := by decide +kernel
theorem k28_2 : block 21 7 0 14 2 33 6 = true := by decide +kernel
theorem k28_3 : block 21 7 0 16 2 16 4 = true := by decide +kernel
theorem k28_4 : block 21 7 0 16 2 20 3 = true := by decide +kernel
theorem k28_5 : block 21 7 0 16 2 23 2 = true := by decide +kernel
theorem k28_6 : block 21 7 0 16 2 25 2 = true := by decide +kernel
theorem k28_7 : block 21 7 0 16 2 27 2 = true := by decide +kernel
theorem k28_8 : block 21 7 0 16 2 29 2 = true := by decide +kernel
theorem k28_9 : block 21 7 0 16 2 31 3 = true := by decide +kernel
theorem k28_10 : block 21 7 0 16 2 34 5 = true := by decide +kernel
theorem k28_11 : block 21 7 0 18 2 18 4 = true := by decide +kernel
theorem k28_12 : block 21 7 0 18 2 22 2 = true := by decide +kernel
theorem k28_13 : block 21 7 0 18 2 24 2 = true := by decide +kernel
theorem k28_14 : block 21 7 0 18 2 26 2 = true := by decide +kernel
theorem k28_15 : block 21 7 0 18 2 28 2 = true := by decide +kernel
theorem k28_16 : block 21 7 0 18 2 30 3 = true := by decide +kernel
theorem k28_17 : block 21 7 0 18 2 33 6 = true := by decide +kernel
theorem k28_18 : block 21 7 0 20 1 20 6 = true := by decide +kernel
theorem k28_19 : block 21 7 0 20 1 26 6 = true := by decide +kernel
theorem k28_20 : block 21 7 0 20 1 32 7 = true := by decide +kernel
theorem k28_21 : block 21 7 0 21 2 21 4 = true := by decide +kernel
theorem k28_22 : block 21 7 0 21 2 25 3 = true := by decide +kernel
theorem k28_23 : block 21 7 0 21 2 28 3 = true := by decide +kernel
theorem k28_24 : block 21 7 0 21 2 31 3 = true := by decide +kernel
theorem k28_25 : block 21 7 0 21 2 34 5 = true := by decide +kernel
theorem k28_26 : block 21 7 0 23 2 23 4 = true := by decide +kernel
theorem k28_27 : block 21 7 0 23 2 27 3 = true := by decide +kernel
theorem k28_28 : block 21 7 0 23 2 30 3 = true := by decide +kernel
theorem k28_29 : block 21 7 0 23 2 33 6 = true := by decide +kernel

/-- The blocks of `S = 21` in this part. -/
def l28_21 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 14, 2, 30, 3), (0, 14, 2, 33, 6), (0, 16, 2, 16, 4), (0, 16, 2, 20, 3), (0, 16, 2, 23, 2), (0, 16, 2, 25, 2),
   (0, 16, 2, 27, 2), (0, 16, 2, 29, 2), (0, 16, 2, 31, 3), (0, 16, 2, 34, 5), (0, 18, 2, 18, 4), (0, 18, 2, 22, 2),
   (0, 18, 2, 24, 2), (0, 18, 2, 26, 2), (0, 18, 2, 28, 2), (0, 18, 2, 30, 3), (0, 18, 2, 33, 6), (0, 20, 1, 20, 6),
   (0, 20, 1, 26, 6), (0, 20, 1, 32, 7), (0, 21, 2, 21, 4), (0, 21, 2, 25, 3), (0, 21, 2, 28, 3), (0, 21, 2, 31, 3),
   (0, 21, 2, 34, 5), (0, 23, 2, 23, 4), (0, 23, 2, 27, 3), (0, 23, 2, 30, 3), (0, 23, 2, 33, 6)]

theorem o28_21 : Ok 21 7 l28_21 :=
  .cons k28_1 <| .cons k28_2 <| .cons k28_3 <| .cons k28_4 <| .cons k28_5 <| .cons k28_6 <| .cons k28_7 <|
  .cons k28_8 <| .cons k28_9 <| .cons k28_10 <| .cons k28_11 <| .cons k28_12 <| .cons k28_13 <| .cons k28_14 <|
  .cons k28_15 <| .cons k28_16 <| .cons k28_17 <| .cons k28_18 <| .cons k28_19 <| .cons k28_20 <| .cons k28_21 <|
  .cons k28_22 <| .cons k28_23 <| .cons k28_24 <| .cons k28_25 <| .cons k28_26 <| .cons k28_27 <| .cons k28_28 <|
  .cons k28_29 <| .nil

end VolumeGap.SmallRange
