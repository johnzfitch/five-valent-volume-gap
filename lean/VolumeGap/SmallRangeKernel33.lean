/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 33.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k33_1 : block 23 7 0 12 2 22 2 = true := by decide +kernel
theorem k33_2 : block 23 7 0 12 2 24 2 = true := by decide +kernel
theorem k33_3 : block 23 7 0 12 2 26 2 = true := by decide +kernel
theorem k33_4 : block 23 7 0 12 2 28 2 = true := by decide +kernel
theorem k33_5 : block 23 7 0 12 2 30 3 = true := by decide +kernel
theorem k33_6 : block 23 7 0 12 2 33 6 = true := by decide +kernel
theorem k33_7 : block 23 7 0 14 2 14 5 = true := by decide +kernel
theorem k33_8 : block 23 7 0 14 2 19 3 = true := by decide +kernel
theorem k33_9 : block 23 7 0 14 2 22 2 = true := by decide +kernel
theorem k33_10 : block 23 7 0 14 2 24 2 = true := by decide +kernel
theorem k33_11 : block 23 7 0 14 2 26 2 = true := by decide +kernel
theorem k33_12 : block 23 7 0 14 2 28 2 = true := by decide +kernel
theorem k33_13 : block 23 7 0 14 2 30 3 = true := by decide +kernel
theorem k33_14 : block 23 7 0 14 2 33 6 = true := by decide +kernel
theorem k33_15 : block 23 7 0 16 1 16 7 = true := by decide +kernel
theorem k33_16 : block 23 7 0 16 1 23 4 = true := by decide +kernel
theorem k33_17 : block 23 7 0 16 1 27 4 = true := by decide +kernel
theorem k33_18 : block 23 7 0 16 1 31 8 = true := by decide +kernel
theorem k33_19 : block 23 7 0 17 2 17 4 = true := by decide +kernel
theorem k33_20 : block 23 7 0 17 2 21 2 = true := by decide +kernel
theorem k33_21 : block 23 7 0 17 2 23 2 = true := by decide +kernel
theorem k33_22 : block 23 7 0 17 2 25 2 = true := by decide +kernel
theorem k33_23 : block 23 7 0 17 2 27 2 = true := by decide +kernel
theorem k33_24 : block 23 7 0 17 2 29 2 = true := by decide +kernel
theorem k33_25 : block 23 7 0 17 2 31 3 = true := by decide +kernel
theorem k33_26 : block 23 7 0 17 2 34 5 = true := by decide +kernel
theorem k33_27 : block 23 7 0 19 2 19 3 = true := by decide +kernel
theorem k33_28 : block 23 7 0 19 2 22 2 = true := by decide +kernel

/-- The blocks of `S = 23` in this part. -/
def l33_23 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 12, 2, 22, 2), (0, 12, 2, 24, 2), (0, 12, 2, 26, 2), (0, 12, 2, 28, 2), (0, 12, 2, 30, 3), (0, 12, 2, 33, 6),
   (0, 14, 2, 14, 5), (0, 14, 2, 19, 3), (0, 14, 2, 22, 2), (0, 14, 2, 24, 2), (0, 14, 2, 26, 2), (0, 14, 2, 28, 2),
   (0, 14, 2, 30, 3), (0, 14, 2, 33, 6), (0, 16, 1, 16, 7), (0, 16, 1, 23, 4), (0, 16, 1, 27, 4), (0, 16, 1, 31, 8),
   (0, 17, 2, 17, 4), (0, 17, 2, 21, 2), (0, 17, 2, 23, 2), (0, 17, 2, 25, 2), (0, 17, 2, 27, 2), (0, 17, 2, 29, 2),
   (0, 17, 2, 31, 3), (0, 17, 2, 34, 5), (0, 19, 2, 19, 3), (0, 19, 2, 22, 2)]

theorem o33_23 : Ok 23 7 l33_23 :=
  .cons k33_1 <| .cons k33_2 <| .cons k33_3 <| .cons k33_4 <| .cons k33_5 <| .cons k33_6 <| .cons k33_7 <|
  .cons k33_8 <| .cons k33_9 <| .cons k33_10 <| .cons k33_11 <| .cons k33_12 <| .cons k33_13 <| .cons k33_14 <|
  .cons k33_15 <| .cons k33_16 <| .cons k33_17 <| .cons k33_18 <| .cons k33_19 <| .cons k33_20 <| .cons k33_21 <|
  .cons k33_22 <| .cons k33_23 <| .cons k33_24 <| .cons k33_25 <| .cons k33_26 <| .cons k33_27 <| .cons k33_28 <| .nil

end VolumeGap.SmallRange
