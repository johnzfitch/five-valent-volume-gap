/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 57.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k57_1 : block 31 8 0 6 2 32 7 = true := by decide +kernel
theorem k57_2 : block 31 8 0 8 2 8 12 = true := by decide +kernel
theorem k57_3 : block 31 8 0 8 2 20 5 = true := by decide +kernel
theorem k57_4 : block 31 8 0 8 2 25 2 = true := by decide +kernel
theorem k57_5 : block 31 8 0 8 2 27 2 = true := by decide +kernel
theorem k57_6 : block 31 8 0 8 2 29 2 = true := by decide +kernel
theorem k57_7 : block 31 8 0 8 2 31 2 = true := by decide +kernel
theorem k57_8 : block 31 8 0 8 2 33 6 = true := by decide +kernel
theorem k57_9 : block 31 8 0 10 2 10 8 = true := by decide +kernel
theorem k57_10 : block 31 8 0 10 2 18 3 = true := by decide +kernel
theorem k57_11 : block 31 8 0 10 2 21 4 = true := by decide +kernel
theorem k57_12 : block 31 8 0 10 2 25 3 = true := by decide +kernel
theorem k57_13 : block 31 8 0 10 2 28 3 = true := by decide +kernel
theorem k57_14 : block 31 8 0 10 2 31 3 = true := by decide +kernel
theorem k57_15 : block 31 8 0 10 2 34 5 = true := by decide +kernel
theorem k57_16 : block 31 8 0 12 2 12 9 = true := by decide +kernel
theorem k57_17 : block 31 8 0 12 2 21 3 = true := by decide +kernel
theorem k57_18 : block 31 8 0 12 2 24 2 = true := by decide +kernel
theorem k57_19 : block 31 8 0 12 2 26 2 = true := by decide +kernel
theorem k57_20 : block 31 8 0 12 2 28 2 = true := by decide +kernel
theorem k57_21 : block 31 8 0 12 2 30 2 = true := by decide +kernel
theorem k57_22 : block 31 8 0 12 2 32 3 = true := by decide +kernel
theorem k57_23 : block 31 8 0 12 2 35 4 = true := by decide +kernel
theorem k57_24 : block 31 8 0 14 2 14 7 = true := by decide +kernel
theorem k57_25 : block 31 8 0 14 2 21 3 = true := by decide +kernel
theorem k57_26 : block 31 8 0 14 2 24 2 = true := by decide +kernel
theorem k57_27 : block 31 8 0 14 2 26 2 = true := by decide +kernel

/-- The blocks of `S = 31` in this part. -/
def l57_31 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 6, 2, 32, 7), (0, 8, 2, 8, 12), (0, 8, 2, 20, 5), (0, 8, 2, 25, 2), (0, 8, 2, 27, 2), (0, 8, 2, 29, 2),
   (0, 8, 2, 31, 2), (0, 8, 2, 33, 6), (0, 10, 2, 10, 8), (0, 10, 2, 18, 3), (0, 10, 2, 21, 4), (0, 10, 2, 25, 3),
   (0, 10, 2, 28, 3), (0, 10, 2, 31, 3), (0, 10, 2, 34, 5), (0, 12, 2, 12, 9), (0, 12, 2, 21, 3), (0, 12, 2, 24, 2),
   (0, 12, 2, 26, 2), (0, 12, 2, 28, 2), (0, 12, 2, 30, 2), (0, 12, 2, 32, 3), (0, 12, 2, 35, 4), (0, 14, 2, 14, 7),
   (0, 14, 2, 21, 3), (0, 14, 2, 24, 2), (0, 14, 2, 26, 2)]

theorem o57_31 : Ok 31 8 l57_31 :=
  .cons k57_1 <| .cons k57_2 <| .cons k57_3 <| .cons k57_4 <| .cons k57_5 <| .cons k57_6 <| .cons k57_7 <|
  .cons k57_8 <| .cons k57_9 <| .cons k57_10 <| .cons k57_11 <| .cons k57_12 <| .cons k57_13 <| .cons k57_14 <|
  .cons k57_15 <| .cons k57_16 <| .cons k57_17 <| .cons k57_18 <| .cons k57_19 <| .cons k57_20 <| .cons k57_21 <|
  .cons k57_22 <| .cons k57_23 <| .cons k57_24 <| .cons k57_25 <| .cons k57_26 <| .cons k57_27 <| .nil

end VolumeGap.SmallRange
