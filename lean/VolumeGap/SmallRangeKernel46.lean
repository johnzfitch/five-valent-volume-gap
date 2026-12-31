/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 46.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k46_1 : block 27 7 0 19 2 32 2 = true := by decide +kernel
theorem k46_2 : block 27 7 0 19 2 34 5 = true := by decide +kernel
theorem k46_3 : block 27 7 0 21 2 21 3 = true := by decide +kernel
theorem k46_4 : block 27 7 0 21 2 24 2 = true := by decide +kernel
theorem k46_5 : block 27 7 0 21 2 26 2 = true := by decide +kernel
theorem k46_6 : block 27 7 0 21 2 28 2 = true := by decide +kernel
theorem k46_7 : block 27 7 0 21 2 30 2 = true := by decide +kernel
theorem k46_8 : block 27 7 0 21 2 32 3 = true := by decide +kernel
theorem k46_9 : block 27 7 0 21 2 35 4 = true := by decide +kernel
theorem k46_10 : block 27 7 0 23 2 23 3 = true := by decide +kernel
theorem k46_11 : block 27 7 0 23 2 26 2 = true := by decide +kernel
theorem k46_12 : block 27 7 0 23 2 28 2 = true := by decide +kernel
theorem k46_13 : block 27 7 0 23 2 30 2 = true := by decide +kernel
theorem k46_14 : block 27 7 0 23 2 32 3 = true := by decide +kernel
theorem k46_15 : block 27 7 0 23 2 35 4 = true := by decide +kernel
theorem k46_16 : block 27 7 0 25 2 25 4 = true := by decide +kernel
theorem k46_17 : block 27 7 0 25 2 29 2 = true := by decide +kernel
theorem k46_18 : block 27 7 0 25 2 31 3 = true := by decide +kernel
theorem k46_19 : block 27 7 0 25 2 34 5 = true := by decide +kernel
theorem k46_20 : block 27 7 0 27 2 27 4 = true := by decide +kernel
theorem k46_21 : block 27 7 0 27 2 31 3 = true := by decide +kernel
theorem k46_22 : block 27 7 0 27 2 34 5 = true := by decide +kernel
theorem k46_23 : block 27 7 0 29 2 29 5 = true := by decide +kernel
theorem k46_24 : block 27 7 0 29 2 34 5 = true := by decide +kernel
theorem k46_25 : block 27 7 0 31 2 31 8 = true := by decide +kernel
theorem k46_26 : block 27 7 0 33 6 33 6 = true := by decide +kernel
theorem k46_27 : block 27 7 1 2 7 2 25 = true := by decide +kernel
theorem k46_28 : block 27 7 1 2 7 27 4 = true := by decide +kernel
theorem k46_29 : block 27 7 1 2 7 31 8 = true := by decide +kernel

/-- The blocks of `S = 27` in this part. -/
def l46_27 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 19, 2, 32, 2), (0, 19, 2, 34, 5), (0, 21, 2, 21, 3), (0, 21, 2, 24, 2), (0, 21, 2, 26, 2), (0, 21, 2, 28, 2),
   (0, 21, 2, 30, 2), (0, 21, 2, 32, 3), (0, 21, 2, 35, 4), (0, 23, 2, 23, 3), (0, 23, 2, 26, 2), (0, 23, 2, 28, 2),
   (0, 23, 2, 30, 2), (0, 23, 2, 32, 3), (0, 23, 2, 35, 4), (0, 25, 2, 25, 4), (0, 25, 2, 29, 2), (0, 25, 2, 31, 3),
   (0, 25, 2, 34, 5), (0, 27, 2, 27, 4), (0, 27, 2, 31, 3), (0, 27, 2, 34, 5), (0, 29, 2, 29, 5), (0, 29, 2, 34, 5),
   (0, 31, 2, 31, 8), (0, 33, 6, 33, 6), (1, 2, 7, 2, 25), (1, 2, 7, 27, 4), (1, 2, 7, 31, 8)]

theorem o46_27 : Ok 27 7 l46_27 :=
  .cons k46_1 <| .cons k46_2 <| .cons k46_3 <| .cons k46_4 <| .cons k46_5 <| .cons k46_6 <| .cons k46_7 <|
  .cons k46_8 <| .cons k46_9 <| .cons k46_10 <| .cons k46_11 <| .cons k46_12 <| .cons k46_13 <| .cons k46_14 <|
  .cons k46_15 <| .cons k46_16 <| .cons k46_17 <| .cons k46_18 <| .cons k46_19 <| .cons k46_20 <| .cons k46_21 <|
  .cons k46_22 <| .cons k46_23 <| .cons k46_24 <| .cons k46_25 <| .cons k46_26 <| .cons k46_27 <| .cons k46_28 <|
  .cons k46_29 <| .nil

end VolumeGap.SmallRange
