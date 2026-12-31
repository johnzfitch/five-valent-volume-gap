/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 22.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k22_1 : block 19 6 0 6 3 26 3 = true := by decide +kernel
theorem k22_2 : block 19 6 0 6 3 29 4 = true := by decide +kernel
theorem k22_3 : block 19 6 0 6 3 33 6 = true := by decide +kernel
theorem k22_4 : block 19 6 0 9 2 9 10 = true := by decide +kernel
theorem k22_5 : block 19 6 0 9 2 19 4 = true := by decide +kernel
theorem k22_6 : block 19 6 0 9 2 23 4 = true := by decide +kernel
theorem k22_7 : block 19 6 0 9 2 27 4 = true := by decide +kernel
theorem k22_8 : block 19 6 0 9 2 31 8 = true := by decide +kernel
theorem k22_9 : block 19 6 0 11 2 11 7 = true := by decide +kernel
theorem k22_10 : block 19 6 0 11 2 18 4 = true := by decide +kernel
theorem k22_11 : block 19 6 0 11 2 22 3 = true := by decide +kernel
theorem k22_12 : block 19 6 0 11 2 25 3 = true := by decide +kernel
theorem k22_13 : block 19 6 0 11 2 28 3 = true := by decide +kernel
theorem k22_14 : block 19 6 0 11 2 31 5 = true := by decide +kernel
theorem k22_15 : block 19 6 0 11 2 36 3 = true := by decide +kernel
theorem k22_16 : block 19 6 0 13 2 13 6 = true := by decide +kernel
theorem k22_17 : block 19 6 0 13 2 19 3 = true := by decide +kernel
theorem k22_18 : block 19 6 0 13 2 22 3 = true := by decide +kernel
theorem k22_19 : block 19 6 0 13 2 25 3 = true := by decide +kernel
theorem k22_20 : block 19 6 0 13 2 28 3 = true := by decide +kernel
theorem k22_21 : block 19 6 0 13 2 31 4 = true := by decide +kernel
theorem k22_22 : block 19 6 0 13 2 35 4 = true := by decide +kernel
theorem k22_23 : block 19 6 0 15 2 15 5 = true := by decide +kernel
theorem k22_24 : block 19 6 0 15 2 20 3 = true := by decide +kernel

/-- The blocks of `S = 19` in this part. -/
def l22_19 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 6, 3, 26, 3), (0, 6, 3, 29, 4), (0, 6, 3, 33, 6), (0, 9, 2, 9, 10), (0, 9, 2, 19, 4), (0, 9, 2, 23, 4),
   (0, 9, 2, 27, 4), (0, 9, 2, 31, 8), (0, 11, 2, 11, 7), (0, 11, 2, 18, 4), (0, 11, 2, 22, 3), (0, 11, 2, 25, 3),
   (0, 11, 2, 28, 3), (0, 11, 2, 31, 5), (0, 11, 2, 36, 3), (0, 13, 2, 13, 6), (0, 13, 2, 19, 3), (0, 13, 2, 22, 3),
   (0, 13, 2, 25, 3), (0, 13, 2, 28, 3), (0, 13, 2, 31, 4), (0, 13, 2, 35, 4), (0, 15, 2, 15, 5), (0, 15, 2, 20, 3)]

theorem o22_19 : Ok 19 6 l22_19 :=
  .cons k22_1 <| .cons k22_2 <| .cons k22_3 <| .cons k22_4 <| .cons k22_5 <| .cons k22_6 <| .cons k22_7 <|
  .cons k22_8 <| .cons k22_9 <| .cons k22_10 <| .cons k22_11 <| .cons k22_12 <| .cons k22_13 <| .cons k22_14 <|
  .cons k22_15 <| .cons k22_16 <| .cons k22_17 <| .cons k22_18 <| .cons k22_19 <| .cons k22_20 <| .cons k22_21 <|
  .cons k22_22 <| .cons k22_23 <| .cons k22_24 <| .nil

end VolumeGap.SmallRange
