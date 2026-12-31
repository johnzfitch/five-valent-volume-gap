/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 19.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k19_1 : block 17 6 0 21 2 30 5 = true := by decide +kernel
theorem k19_2 : block 17 6 0 21 2 35 4 = true := by decide +kernel
theorem k19_3 : block 17 6 0 23 2 23 5 = true := by decide +kernel
theorem k19_4 : block 17 6 0 23 2 28 5 = true := by decide +kernel
theorem k19_5 : block 17 6 0 23 2 33 6 = true := by decide +kernel
theorem k19_6 : block 17 6 0 25 2 25 6 = true := by decide +kernel
theorem k19_7 : block 17 6 0 25 2 31 8 = true := by decide +kernel
theorem k19_8 : block 17 6 0 27 3 27 6 = true := by decide +kernel
theorem k19_9 : block 17 6 0 27 3 33 6 = true := by decide +kernel
theorem k19_10 : block 17 6 0 30 9 30 9 = true := by decide +kernel
theorem k19_11 : block 17 6 1 2 8 2 15 = true := by decide +kernel
theorem k19_12 : block 17 6 1 2 8 17 3 = true := by decide +kernel
theorem k19_13 : block 17 6 1 2 8 20 2 = true := by decide +kernel
theorem k19_14 : block 17 6 1 2 8 22 3 = true := by decide +kernel
theorem k19_15 : block 17 6 1 2 8 25 3 = true := by decide +kernel
theorem k19_16 : block 17 6 1 2 8 28 11 = true := by decide +kernel
theorem k19_17 : block 17 6 1 10 4 10 7 = true := by decide +kernel
theorem k19_18 : block 17 6 1 10 4 17 4 = true := by decide +kernel
theorem k19_19 : block 17 6 1 10 4 21 5 = true := by decide +kernel
theorem k19_20 : block 17 6 1 10 4 26 13 = true := by decide +kernel
theorem k19_21 : block 17 6 1 14 4 14 5 = true := by decide +kernel
theorem k19_22 : block 17 6 1 14 4 19 3 = true := by decide +kernel
theorem k19_23 : block 17 6 1 14 4 22 4 = true := by decide +kernel
theorem k19_24 : block 17 6 1 14 4 26 13 = true := by decide +kernel

/-- The blocks of `S = 17` in this part. -/
def l19_17 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 21, 2, 30, 5), (0, 21, 2, 35, 4), (0, 23, 2, 23, 5), (0, 23, 2, 28, 5), (0, 23, 2, 33, 6), (0, 25, 2, 25, 6),
   (0, 25, 2, 31, 8), (0, 27, 3, 27, 6), (0, 27, 3, 33, 6), (0, 30, 9, 30, 9), (1, 2, 8, 2, 15), (1, 2, 8, 17, 3),
   (1, 2, 8, 20, 2), (1, 2, 8, 22, 3), (1, 2, 8, 25, 3), (1, 2, 8, 28, 11), (1, 10, 4, 10, 7), (1, 10, 4, 17, 4),
   (1, 10, 4, 21, 5), (1, 10, 4, 26, 13), (1, 14, 4, 14, 5), (1, 14, 4, 19, 3), (1, 14, 4, 22, 4),
   (1, 14, 4, 26, 13)]

theorem o19_17 : Ok 17 6 l19_17 :=
  .cons k19_1 <| .cons k19_2 <| .cons k19_3 <| .cons k19_4 <| .cons k19_5 <| .cons k19_6 <| .cons k19_7 <|
  .cons k19_8 <| .cons k19_9 <| .cons k19_10 <| .cons k19_11 <| .cons k19_12 <| .cons k19_13 <| .cons k19_14 <|
  .cons k19_15 <| .cons k19_16 <| .cons k19_17 <| .cons k19_18 <| .cons k19_19 <| .cons k19_20 <| .cons k19_21 <|
  .cons k19_22 <| .cons k19_23 <| .cons k19_24 <| .nil

end VolumeGap.SmallRange
