/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 70.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k70_1 : block 35 8 0 2 4 19 3 = true := by decide +kernel
theorem k70_2 : block 35 8 0 2 4 22 2 = true := by decide +kernel
theorem k70_3 : block 35 8 0 2 4 24 2 = true := by decide +kernel
theorem k70_4 : block 35 8 0 2 4 26 2 = true := by decide +kernel
theorem k70_5 : block 35 8 0 2 4 28 2 = true := by decide +kernel
theorem k70_6 : block 35 8 0 2 4 30 3 = true := by decide +kernel
theorem k70_7 : block 35 8 0 2 4 33 6 = true := by decide +kernel
theorem k70_8 : block 35 8 0 6 2 6 11 = true := by decide +kernel
theorem k70_9 : block 35 8 0 6 2 17 4 = true := by decide +kernel
theorem k70_10 : block 35 8 0 6 2 21 3 = true := by decide +kernel
theorem k70_11 : block 35 8 0 6 2 24 3 = true := by decide +kernel
theorem k70_12 : block 35 8 0 6 2 27 3 = true := by decide +kernel
theorem k70_13 : block 35 8 0 6 2 30 2 = true := by decide +kernel
theorem k70_14 : block 35 8 0 6 2 32 7 = true := by decide +kernel
theorem k70_15 : block 35 8 0 8 3 8 10 = true := by decide +kernel
theorem k70_16 : block 35 8 0 8 3 18 2 = true := by decide +kernel
theorem k70_17 : block 35 8 0 8 3 20 2 = true := by decide +kernel
theorem k70_18 : block 35 8 0 8 3 22 2 = true := by decide +kernel
theorem k70_19 : block 35 8 0 8 3 24 1 = true := by decide +kernel
theorem k70_20 : block 35 8 0 8 3 25 3 = true := by decide +kernel
theorem k70_21 : block 35 8 0 8 3 28 2 = true := by decide +kernel
theorem k70_22 : block 35 8 0 8 3 30 2 = true := by decide +kernel
theorem k70_23 : block 35 8 0 8 3 32 1 = true := by decide +kernel
theorem k70_24 : block 35 8 0 8 3 33 2 = true := by decide +kernel
theorem k70_25 : block 35 8 0 8 3 35 4 = true := by decide +kernel
theorem k70_26 : block 35 8 0 11 2 11 10 = true := by decide +kernel
theorem k70_27 : block 35 8 0 11 2 21 4 = true := by decide +kernel
theorem k70_28 : block 35 8 0 11 2 25 3 = true := by decide +kernel
theorem k70_29 : block 35 8 0 11 2 28 2 = true := by decide +kernel
theorem k70_30 : block 35 8 0 11 2 30 1 = true := by decide +kernel

/-- The blocks of `S = 35` in this part. -/
def l70_35 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 19, 3), (0, 2, 4, 22, 2), (0, 2, 4, 24, 2), (0, 2, 4, 26, 2), (0, 2, 4, 28, 2), (0, 2, 4, 30, 3),
   (0, 2, 4, 33, 6), (0, 6, 2, 6, 11), (0, 6, 2, 17, 4), (0, 6, 2, 21, 3), (0, 6, 2, 24, 3), (0, 6, 2, 27, 3),
   (0, 6, 2, 30, 2), (0, 6, 2, 32, 7), (0, 8, 3, 8, 10), (0, 8, 3, 18, 2), (0, 8, 3, 20, 2), (0, 8, 3, 22, 2),
   (0, 8, 3, 24, 1), (0, 8, 3, 25, 3), (0, 8, 3, 28, 2), (0, 8, 3, 30, 2), (0, 8, 3, 32, 1), (0, 8, 3, 33, 2),
   (0, 8, 3, 35, 4), (0, 11, 2, 11, 10), (0, 11, 2, 21, 4), (0, 11, 2, 25, 3), (0, 11, 2, 28, 2), (0, 11, 2, 30, 1)]

theorem o70_35 : Ok 35 8 l70_35 :=
  .cons k70_1 <| .cons k70_2 <| .cons k70_3 <| .cons k70_4 <| .cons k70_5 <| .cons k70_6 <| .cons k70_7 <|
  .cons k70_8 <| .cons k70_9 <| .cons k70_10 <| .cons k70_11 <| .cons k70_12 <| .cons k70_13 <| .cons k70_14 <|
  .cons k70_15 <| .cons k70_16 <| .cons k70_17 <| .cons k70_18 <| .cons k70_19 <| .cons k70_20 <| .cons k70_21 <|
  .cons k70_22 <| .cons k70_23 <| .cons k70_24 <| .cons k70_25 <| .cons k70_26 <| .cons k70_27 <| .cons k70_28 <|
  .cons k70_29 <| .cons k70_30 <| .nil

end VolumeGap.SmallRange
