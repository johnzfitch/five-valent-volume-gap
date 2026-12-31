/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 56.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k56_1 : block 30 8 0 18 2 34 5 = true := by decide +kernel
theorem k56_2 : block 30 8 0 20 2 20 7 = true := by decide +kernel
theorem k56_3 : block 30 8 0 20 2 27 4 = true := by decide +kernel
theorem k56_4 : block 30 8 0 20 2 31 5 = true := by decide +kernel
theorem k56_5 : block 30 8 0 20 2 36 3 = true := by decide +kernel
theorem k56_6 : block 30 8 0 22 2 22 7 = true := by decide +kernel
theorem k56_7 : block 30 8 0 22 2 29 5 = true := by decide +kernel
theorem k56_8 : block 30 8 0 22 2 34 5 = true := by decide +kernel
theorem k56_9 : block 30 8 0 24 2 24 8 = true := by decide +kernel
theorem k56_10 : block 30 8 0 24 2 32 7 = true := by decide +kernel
theorem k56_11 : block 30 8 0 26 2 26 8 = true := by decide +kernel
theorem k56_12 : block 30 8 0 26 2 34 5 = true := by decide +kernel
theorem k56_13 : block 30 8 0 28 3 28 7 = true := by decide +kernel
theorem k56_14 : block 30 8 0 28 3 35 4 = true := by decide +kernel
theorem k56_15 : block 30 8 0 31 8 31 8 = true := by decide +kernel
theorem k56_16 : block 31 8 0 2 4 2 13 = true := by decide +kernel
theorem k56_17 : block 31 8 0 2 4 15 4 = true := by decide +kernel
theorem k56_18 : block 31 8 0 2 4 19 3 = true := by decide +kernel
theorem k56_19 : block 31 8 0 2 4 22 2 = true := by decide +kernel
theorem k56_20 : block 31 8 0 2 4 24 3 = true := by decide +kernel
theorem k56_21 : block 31 8 0 2 4 27 2 = true := by decide +kernel
theorem k56_22 : block 31 8 0 2 4 29 2 = true := by decide +kernel
theorem k56_23 : block 31 8 0 2 4 31 2 = true := by decide +kernel
theorem k56_24 : block 31 8 0 2 4 33 6 = true := by decide +kernel
theorem k56_25 : block 31 8 0 6 2 6 11 = true := by decide +kernel
theorem k56_26 : block 31 8 0 6 2 17 4 = true := by decide +kernel
theorem k56_27 : block 31 8 0 6 2 21 3 = true := by decide +kernel
theorem k56_28 : block 31 8 0 6 2 24 3 = true := by decide +kernel
theorem k56_29 : block 31 8 0 6 2 27 3 = true := by decide +kernel
theorem k56_30 : block 31 8 0 6 2 30 2 = true := by decide +kernel

/-- The blocks of `S = 30` in this part. -/
def l56_30 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 18, 2, 34, 5), (0, 20, 2, 20, 7), (0, 20, 2, 27, 4), (0, 20, 2, 31, 5), (0, 20, 2, 36, 3), (0, 22, 2, 22, 7),
   (0, 22, 2, 29, 5), (0, 22, 2, 34, 5), (0, 24, 2, 24, 8), (0, 24, 2, 32, 7), (0, 26, 2, 26, 8), (0, 26, 2, 34, 5),
   (0, 28, 3, 28, 7), (0, 28, 3, 35, 4), (0, 31, 8, 31, 8)]

theorem o56_30 : Ok 30 8 l56_30 :=
  .cons k56_1 <| .cons k56_2 <| .cons k56_3 <| .cons k56_4 <| .cons k56_5 <| .cons k56_6 <| .cons k56_7 <|
  .cons k56_8 <| .cons k56_9 <| .cons k56_10 <| .cons k56_11 <| .cons k56_12 <| .cons k56_13 <| .cons k56_14 <|
  .cons k56_15 <| .nil

/-- The blocks of `S = 31` in this part. -/
def l56_31 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 13), (0, 2, 4, 15, 4), (0, 2, 4, 19, 3), (0, 2, 4, 22, 2), (0, 2, 4, 24, 3), (0, 2, 4, 27, 2),
   (0, 2, 4, 29, 2), (0, 2, 4, 31, 2), (0, 2, 4, 33, 6), (0, 6, 2, 6, 11), (0, 6, 2, 17, 4), (0, 6, 2, 21, 3),
   (0, 6, 2, 24, 3), (0, 6, 2, 27, 3), (0, 6, 2, 30, 2)]

theorem o56_31 : Ok 31 8 l56_31 :=
  .cons k56_16 <| .cons k56_17 <| .cons k56_18 <| .cons k56_19 <| .cons k56_20 <| .cons k56_21 <| .cons k56_22 <|
  .cons k56_23 <| .cons k56_24 <| .cons k56_25 <| .cons k56_26 <| .cons k56_27 <| .cons k56_28 <| .cons k56_29 <|
  .cons k56_30 <| .nil

end VolumeGap.SmallRange
