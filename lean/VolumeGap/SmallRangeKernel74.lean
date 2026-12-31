/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 74.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k74_1 : block 35 8 1 24 3 33 6 = true := by decide +kernel
theorem k74_2 : block 35 8 1 27 3 27 4 = true := by decide +kernel
theorem k74_3 : block 35 8 1 27 3 31 8 = true := by decide +kernel
theorem k74_4 : block 35 8 1 30 4 30 9 = true := by decide +kernel
theorem k74_5 : block 35 8 1 34 5 34 5 = true := by decide +kernel
theorem k74_6 : block 36 8 0 2 3 2 15 = true := by decide +kernel
theorem k74_7 : block 36 8 0 2 3 17 4 = true := by decide +kernel
theorem k74_8 : block 36 8 0 2 3 21 3 = true := by decide +kernel
theorem k74_9 : block 36 8 0 2 3 24 3 = true := by decide +kernel
theorem k74_10 : block 36 8 0 2 3 27 3 = true := by decide +kernel
theorem k74_11 : block 36 8 0 2 3 30 4 = true := by decide +kernel
theorem k74_12 : block 36 8 0 2 3 34 5 = true := by decide +kernel
theorem k74_13 : block 36 8 0 5 3 5 11 = true := by decide +kernel
theorem k74_14 : block 36 8 0 5 3 16 3 = true := by decide +kernel
theorem k74_15 : block 36 8 0 5 3 19 2 = true := by decide +kernel
theorem k74_16 : block 36 8 0 5 3 21 2 = true := by decide +kernel
theorem k74_17 : block 36 8 0 5 3 23 3 = true := by decide +kernel
theorem k74_18 : block 36 8 0 5 3 26 3 = true := by decide +kernel
theorem k74_19 : block 36 8 0 5 3 29 2 = true := by decide +kernel
theorem k74_20 : block 36 8 0 5 3 31 2 = true := by decide +kernel
theorem k74_21 : block 36 8 0 5 3 33 2 = true := by decide +kernel
theorem k74_22 : block 36 8 0 5 3 35 4 = true := by decide +kernel
theorem k74_23 : block 36 8 0 8 2 8 12 = true := by decide +kernel
theorem k74_24 : block 36 8 0 8 2 20 3 = true := by decide +kernel
theorem k74_25 : block 36 8 0 8 2 23 2 = true := by decide +kernel
theorem k74_26 : block 36 8 0 8 2 25 4 = true := by decide +kernel
theorem k74_27 : block 36 8 0 8 2 29 4 = true := by decide +kernel
theorem k74_28 : block 36 8 0 8 2 33 6 = true := by decide +kernel

/-- The blocks of `S = 35` in this part. -/
def l74_35 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 24, 3, 33, 6), (1, 27, 3, 27, 4), (1, 27, 3, 31, 8), (1, 30, 4, 30, 9), (1, 34, 5, 34, 5)]

theorem o74_35 : Ok 35 8 l74_35 :=
  .cons k74_1 <| .cons k74_2 <| .cons k74_3 <| .cons k74_4 <| .cons k74_5 <| .nil

/-- The blocks of `S = 36` in this part. -/
def l74_36 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 3, 2, 15), (0, 2, 3, 17, 4), (0, 2, 3, 21, 3), (0, 2, 3, 24, 3), (0, 2, 3, 27, 3), (0, 2, 3, 30, 4),
   (0, 2, 3, 34, 5), (0, 5, 3, 5, 11), (0, 5, 3, 16, 3), (0, 5, 3, 19, 2), (0, 5, 3, 21, 2), (0, 5, 3, 23, 3),
   (0, 5, 3, 26, 3), (0, 5, 3, 29, 2), (0, 5, 3, 31, 2), (0, 5, 3, 33, 2), (0, 5, 3, 35, 4), (0, 8, 2, 8, 12),
   (0, 8, 2, 20, 3), (0, 8, 2, 23, 2), (0, 8, 2, 25, 4), (0, 8, 2, 29, 4), (0, 8, 2, 33, 6)]

theorem o74_36 : Ok 36 8 l74_36 :=
  .cons k74_6 <| .cons k74_7 <| .cons k74_8 <| .cons k74_9 <| .cons k74_10 <| .cons k74_11 <| .cons k74_12 <|
  .cons k74_13 <| .cons k74_14 <| .cons k74_15 <| .cons k74_16 <| .cons k74_17 <| .cons k74_18 <| .cons k74_19 <|
  .cons k74_20 <| .cons k74_21 <| .cons k74_22 <| .cons k74_23 <| .cons k74_24 <| .cons k74_25 <| .cons k74_26 <|
  .cons k74_27 <| .cons k74_28 <| .nil

end VolumeGap.SmallRange
