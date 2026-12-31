/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 41.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k41_1 : block 25 7 1 9 4 32 7 = true := by decide +kernel
theorem k41_2 : block 25 7 1 13 3 13 7 = true := by decide +kernel
theorem k41_3 : block 25 7 1 13 3 20 3 = true := by decide +kernel
theorem k41_4 : block 25 7 1 13 3 23 4 = true := by decide +kernel
theorem k41_5 : block 25 7 1 13 3 27 12 = true := by decide +kernel
theorem k41_6 : block 25 7 1 16 2 16 6 = true := by decide +kernel
theorem k41_7 : block 25 7 1 16 2 22 5 = true := by decide +kernel
theorem k41_8 : block 25 7 1 16 2 27 12 = true := by decide +kernel
theorem k41_9 : block 25 7 1 18 3 18 4 = true := by decide +kernel
theorem k41_10 : block 25 7 1 18 3 22 3 = true := by decide +kernel
theorem k41_11 : block 25 7 1 18 3 25 4 = true := by decide +kernel
theorem k41_12 : block 25 7 1 18 3 29 10 = true := by decide +kernel
theorem k41_13 : block 25 7 1 21 3 21 3 = true := by decide +kernel
theorem k41_14 : block 25 7 1 21 3 24 2 = true := by decide +kernel
theorem k41_15 : block 25 7 1 21 3 26 4 = true := by decide +kernel
theorem k41_16 : block 25 7 1 21 3 30 9 = true := by decide +kernel
theorem k41_17 : block 25 7 1 24 3 24 5 = true := by decide +kernel
theorem k41_18 : block 25 7 1 24 3 29 10 = true := by decide +kernel
theorem k41_19 : block 25 7 1 27 2 27 12 = true := by decide +kernel
theorem k41_20 : block 25 7 1 29 5 29 10 = true := by decide +kernel
theorem k41_21 : block 25 7 1 34 5 34 5 = true := by decide +kernel
theorem k41_22 : block 26 7 0 2 4 2 13 = true := by decide +kernel
theorem k41_23 : block 26 7 0 2 4 15 4 = true := by decide +kernel
theorem k41_24 : block 26 7 0 2 4 19 3 = true := by decide +kernel
theorem k41_25 : block 26 7 0 2 4 22 3 = true := by decide +kernel
theorem k41_26 : block 26 7 0 2 4 25 2 = true := by decide +kernel
theorem k41_27 : block 26 7 0 2 4 27 3 = true := by decide +kernel

/-- The blocks of `S = 25` in this part. -/
def l41_25 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 9, 4, 32, 7), (1, 13, 3, 13, 7), (1, 13, 3, 20, 3), (1, 13, 3, 23, 4), (1, 13, 3, 27, 12), (1, 16, 2, 16, 6),
   (1, 16, 2, 22, 5), (1, 16, 2, 27, 12), (1, 18, 3, 18, 4), (1, 18, 3, 22, 3), (1, 18, 3, 25, 4),
   (1, 18, 3, 29, 10), (1, 21, 3, 21, 3), (1, 21, 3, 24, 2), (1, 21, 3, 26, 4), (1, 21, 3, 30, 9),
   (1, 24, 3, 24, 5), (1, 24, 3, 29, 10), (1, 27, 2, 27, 12), (1, 29, 5, 29, 10), (1, 34, 5, 34, 5)]

theorem o41_25 : Ok 25 7 l41_25 :=
  .cons k41_1 <| .cons k41_2 <| .cons k41_3 <| .cons k41_4 <| .cons k41_5 <| .cons k41_6 <| .cons k41_7 <|
  .cons k41_8 <| .cons k41_9 <| .cons k41_10 <| .cons k41_11 <| .cons k41_12 <| .cons k41_13 <| .cons k41_14 <|
  .cons k41_15 <| .cons k41_16 <| .cons k41_17 <| .cons k41_18 <| .cons k41_19 <| .cons k41_20 <| .cons k41_21 <|
  .nil

/-- The blocks of `S = 26` in this part. -/
def l41_26 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 13), (0, 2, 4, 15, 4), (0, 2, 4, 19, 3), (0, 2, 4, 22, 3), (0, 2, 4, 25, 2), (0, 2, 4, 27, 3)]

theorem o41_26 : Ok 26 7 l41_26 :=
  .cons k41_22 <| .cons k41_23 <| .cons k41_24 <| .cons k41_25 <| .cons k41_26 <| .cons k41_27 <| .nil

end VolumeGap.SmallRange
