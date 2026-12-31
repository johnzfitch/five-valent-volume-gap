/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 40.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k40_1 : block 25 7 0 21 2 21 3 = true := by decide +kernel
theorem k40_2 : block 25 7 0 21 2 24 2 = true := by decide +kernel
theorem k40_3 : block 25 7 0 21 2 26 2 = true := by decide +kernel
theorem k40_4 : block 25 7 0 21 2 28 2 = true := by decide +kernel
theorem k40_5 : block 25 7 0 21 2 30 2 = true := by decide +kernel
theorem k40_6 : block 25 7 0 21 2 32 3 = true := by decide +kernel
theorem k40_7 : block 25 7 0 21 2 35 4 = true := by decide +kernel
theorem k40_8 : block 25 7 0 23 1 23 6 = true := by decide +kernel
theorem k40_9 : block 25 7 0 23 1 29 6 = true := by decide +kernel
theorem k40_10 : block 25 7 0 23 1 35 4 = true := by decide +kernel
theorem k40_11 : block 25 7 0 24 2 24 4 = true := by decide +kernel
theorem k40_12 : block 25 7 0 24 2 28 3 = true := by decide +kernel
theorem k40_13 : block 25 7 0 24 2 31 3 = true := by decide +kernel
theorem k40_14 : block 25 7 0 24 2 34 5 = true := by decide +kernel
theorem k40_15 : block 25 7 0 26 2 26 4 = true := by decide +kernel
theorem k40_16 : block 25 7 0 26 2 30 3 = true := by decide +kernel
theorem k40_17 : block 25 7 0 26 2 33 6 = true := by decide +kernel
theorem k40_18 : block 25 7 0 28 2 28 5 = true := by decide +kernel
theorem k40_19 : block 25 7 0 28 2 33 6 = true := by decide +kernel
theorem k40_20 : block 25 7 0 30 2 30 9 = true := by decide +kernel
theorem k40_21 : block 25 7 0 32 7 32 7 = true := by decide +kernel
theorem k40_22 : block 25 7 1 2 7 2 23 = true := by decide +kernel
theorem k40_23 : block 25 7 1 2 7 25 3 = true := by decide +kernel
theorem k40_24 : block 25 7 1 2 7 28 11 = true := by decide +kernel
theorem k40_25 : block 25 7 1 9 4 9 13 = true := by decide +kernel
theorem k40_26 : block 25 7 1 9 4 22 4 = true := by decide +kernel
theorem k40_27 : block 25 7 1 9 4 26 6 = true := by decide +kernel

/-- The blocks of `S = 25` in this part. -/
def l40_25 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 21, 2, 21, 3), (0, 21, 2, 24, 2), (0, 21, 2, 26, 2), (0, 21, 2, 28, 2), (0, 21, 2, 30, 2), (0, 21, 2, 32, 3),
   (0, 21, 2, 35, 4), (0, 23, 1, 23, 6), (0, 23, 1, 29, 6), (0, 23, 1, 35, 4), (0, 24, 2, 24, 4), (0, 24, 2, 28, 3),
   (0, 24, 2, 31, 3), (0, 24, 2, 34, 5), (0, 26, 2, 26, 4), (0, 26, 2, 30, 3), (0, 26, 2, 33, 6), (0, 28, 2, 28, 5),
   (0, 28, 2, 33, 6), (0, 30, 2, 30, 9), (0, 32, 7, 32, 7), (1, 2, 7, 2, 23), (1, 2, 7, 25, 3), (1, 2, 7, 28, 11),
   (1, 9, 4, 9, 13), (1, 9, 4, 22, 4), (1, 9, 4, 26, 6)]

theorem o40_25 : Ok 25 7 l40_25 :=
  .cons k40_1 <| .cons k40_2 <| .cons k40_3 <| .cons k40_4 <| .cons k40_5 <| .cons k40_6 <| .cons k40_7 <|
  .cons k40_8 <| .cons k40_9 <| .cons k40_10 <| .cons k40_11 <| .cons k40_12 <| .cons k40_13 <| .cons k40_14 <|
  .cons k40_15 <| .cons k40_16 <| .cons k40_17 <| .cons k40_18 <| .cons k40_19 <| .cons k40_20 <| .cons k40_21 <|
  .cons k40_22 <| .cons k40_23 <| .cons k40_24 <| .cons k40_25 <| .cons k40_26 <| .cons k40_27 <| .nil

end VolumeGap.SmallRange
