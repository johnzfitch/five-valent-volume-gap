/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 75.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k75_1 : block 36 8 0 10 2 10 8 = true := by decide +kernel
theorem k75_2 : block 36 8 0 10 2 18 3 = true := by decide +kernel
theorem k75_3 : block 36 8 0 10 2 21 4 = true := by decide +kernel
theorem k75_4 : block 36 8 0 10 2 25 3 = true := by decide +kernel
theorem k75_5 : block 36 8 0 10 2 28 2 = true := by decide +kernel
theorem k75_6 : block 36 8 0 10 2 30 2 = true := by decide +kernel
theorem k75_7 : block 36 8 0 10 2 32 5 = true := by decide +kernel
theorem k75_8 : block 36 8 0 10 2 37 2 = true := by decide +kernel
theorem k75_9 : block 36 8 0 12 2 12 9 = true := by decide +kernel
theorem k75_10 : block 36 8 0 12 2 21 4 = true := by decide +kernel
theorem k75_11 : block 36 8 0 12 2 25 3 = true := by decide +kernel
theorem k75_12 : block 36 8 0 12 2 28 3 = true := by decide +kernel
theorem k75_13 : block 36 8 0 12 2 31 4 = true := by decide +kernel
theorem k75_14 : block 36 8 0 12 2 35 4 = true := by decide +kernel
theorem k75_15 : block 36 8 0 14 2 14 8 = true := by decide +kernel
theorem k75_16 : block 36 8 0 14 2 22 4 = true := by decide +kernel
theorem k75_17 : block 36 8 0 14 2 26 3 = true := by decide +kernel
theorem k75_18 : block 36 8 0 14 2 29 3 = true := by decide +kernel
theorem k75_19 : block 36 8 0 14 2 32 4 = true := by decide +kernel
theorem k75_20 : block 36 8 0 14 2 36 3 = true := by decide +kernel
theorem k75_21 : block 36 8 0 16 2 16 7 = true := by decide +kernel
theorem k75_22 : block 36 8 0 16 2 23 4 = true := by decide +kernel
theorem k75_23 : block 36 8 0 16 2 27 3 = true := by decide +kernel
theorem k75_24 : block 36 8 0 16 2 30 3 = true := by decide +kernel
theorem k75_25 : block 36 8 0 16 2 33 5 = true := by decide +kernel
theorem k75_26 : block 36 8 0 16 2 38 1 = true := by decide +kernel
theorem k75_27 : block 36 8 0 18 2 18 7 = true := by decide +kernel
theorem k75_28 : block 36 8 0 18 2 25 3 = true := by decide +kernel
theorem k75_29 : block 36 8 0 18 2 28 3 = true := by decide +kernel

/-- The blocks of `S = 36` in this part. -/
def l75_36 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 10, 2, 10, 8), (0, 10, 2, 18, 3), (0, 10, 2, 21, 4), (0, 10, 2, 25, 3), (0, 10, 2, 28, 2), (0, 10, 2, 30, 2),
   (0, 10, 2, 32, 5), (0, 10, 2, 37, 2), (0, 12, 2, 12, 9), (0, 12, 2, 21, 4), (0, 12, 2, 25, 3), (0, 12, 2, 28, 3),
   (0, 12, 2, 31, 4), (0, 12, 2, 35, 4), (0, 14, 2, 14, 8), (0, 14, 2, 22, 4), (0, 14, 2, 26, 3), (0, 14, 2, 29, 3),
   (0, 14, 2, 32, 4), (0, 14, 2, 36, 3), (0, 16, 2, 16, 7), (0, 16, 2, 23, 4), (0, 16, 2, 27, 3), (0, 16, 2, 30, 3),
   (0, 16, 2, 33, 5), (0, 16, 2, 38, 1), (0, 18, 2, 18, 7), (0, 18, 2, 25, 3), (0, 18, 2, 28, 3)]

theorem o75_36 : Ok 36 8 l75_36 :=
  .cons k75_1 <| .cons k75_2 <| .cons k75_3 <| .cons k75_4 <| .cons k75_5 <| .cons k75_6 <| .cons k75_7 <|
  .cons k75_8 <| .cons k75_9 <| .cons k75_10 <| .cons k75_11 <| .cons k75_12 <| .cons k75_13 <| .cons k75_14 <|
  .cons k75_15 <| .cons k75_16 <| .cons k75_17 <| .cons k75_18 <| .cons k75_19 <| .cons k75_20 <| .cons k75_21 <|
  .cons k75_22 <| .cons k75_23 <| .cons k75_24 <| .cons k75_25 <| .cons k75_26 <| .cons k75_27 <| .cons k75_28 <|
  .cons k75_29 <| .nil

end VolumeGap.SmallRange
