/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 78.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k78_1 : block 37 8 0 14 2 14 8 = true := by decide +kernel
theorem k78_2 : block 37 8 0 14 2 22 3 = true := by decide +kernel
theorem k78_3 : block 37 8 0 14 2 25 2 = true := by decide +kernel
theorem k78_4 : block 37 8 0 14 2 27 2 = true := by decide +kernel
theorem k78_5 : block 37 8 0 14 2 29 2 = true := by decide +kernel
theorem k78_6 : block 37 8 0 14 2 31 2 = true := by decide +kernel
theorem k78_7 : block 37 8 0 14 2 33 3 = true := by decide +kernel
theorem k78_8 : block 37 8 0 14 2 36 3 = true := by decide +kernel
theorem k78_9 : block 37 8 0 16 2 16 7 = true := by decide +kernel
theorem k78_10 : block 37 8 0 16 2 23 2 = true := by decide +kernel
theorem k78_11 : block 37 8 0 16 2 25 2 = true := by decide +kernel
theorem k78_12 : block 37 8 0 16 2 27 2 = true := by decide +kernel
theorem k78_13 : block 37 8 0 16 2 29 2 = true := by decide +kernel
theorem k78_14 : block 37 8 0 16 2 31 2 = true := by decide +kernel
theorem k78_15 : block 37 8 0 16 2 33 2 = true := by decide +kernel
theorem k78_16 : block 37 8 0 16 2 35 4 = true := by decide +kernel
theorem k78_17 : block 37 8 0 18 1 18 8 = true := by decide +kernel
theorem k78_18 : block 37 8 0 18 1 26 3 = true := by decide +kernel
theorem k78_19 : block 37 8 0 18 1 29 3 = true := by decide +kernel
theorem k78_20 : block 37 8 0 18 1 32 5 = true := by decide +kernel
theorem k78_21 : block 37 8 0 18 1 37 2 = true := by decide +kernel
theorem k78_22 : block 37 8 0 19 1 19 6 = true := by decide +kernel
theorem k78_23 : block 37 8 0 19 1 25 4 = true := by decide +kernel
theorem k78_24 : block 37 8 0 19 1 29 3 = true := by decide +kernel
theorem k78_25 : block 37 8 0 19 1 32 5 = true := by decide +kernel
theorem k78_26 : block 37 8 0 19 1 37 2 = true := by decide +kernel
theorem k78_27 : block 37 8 0 20 1 20 5 = true := by decide +kernel
theorem k78_28 : block 37 8 0 20 1 25 3 = true := by decide +kernel
theorem k78_29 : block 37 8 0 20 1 28 3 = true := by decide +kernel
theorem k78_30 : block 37 8 0 20 1 31 3 = true := by decide +kernel
theorem k78_31 : block 37 8 0 20 1 34 5 = true := by decide +kernel

/-- The blocks of `S = 37` in this part. -/
def l78_37 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 14, 2, 14, 8), (0, 14, 2, 22, 3), (0, 14, 2, 25, 2), (0, 14, 2, 27, 2), (0, 14, 2, 29, 2), (0, 14, 2, 31, 2),
   (0, 14, 2, 33, 3), (0, 14, 2, 36, 3), (0, 16, 2, 16, 7), (0, 16, 2, 23, 2), (0, 16, 2, 25, 2), (0, 16, 2, 27, 2),
   (0, 16, 2, 29, 2), (0, 16, 2, 31, 2), (0, 16, 2, 33, 2), (0, 16, 2, 35, 4), (0, 18, 1, 18, 8), (0, 18, 1, 26, 3),
   (0, 18, 1, 29, 3), (0, 18, 1, 32, 5), (0, 18, 1, 37, 2), (0, 19, 1, 19, 6), (0, 19, 1, 25, 4), (0, 19, 1, 29, 3),
   (0, 19, 1, 32, 5), (0, 19, 1, 37, 2), (0, 20, 1, 20, 5), (0, 20, 1, 25, 3), (0, 20, 1, 28, 3), (0, 20, 1, 31, 3),
   (0, 20, 1, 34, 5)]

theorem o78_37 : Ok 37 8 l78_37 :=
  .cons k78_1 <| .cons k78_2 <| .cons k78_3 <| .cons k78_4 <| .cons k78_5 <| .cons k78_6 <| .cons k78_7 <|
  .cons k78_8 <| .cons k78_9 <| .cons k78_10 <| .cons k78_11 <| .cons k78_12 <| .cons k78_13 <| .cons k78_14 <|
  .cons k78_15 <| .cons k78_16 <| .cons k78_17 <| .cons k78_18 <| .cons k78_19 <| .cons k78_20 <| .cons k78_21 <|
  .cons k78_22 <| .cons k78_23 <| .cons k78_24 <| .cons k78_25 <| .cons k78_26 <| .cons k78_27 <| .cons k78_28 <|
  .cons k78_29 <| .cons k78_30 <| .cons k78_31 <| .nil

end VolumeGap.SmallRange
