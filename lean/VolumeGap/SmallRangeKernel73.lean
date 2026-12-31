/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 73.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k73_1 : block 35 8 0 28 3 31 2 = true := by decide +kernel
theorem k73_2 : block 35 8 0 28 3 33 2 = true := by decide +kernel
theorem k73_3 : block 35 8 0 28 3 35 4 = true := by decide +kernel
theorem k73_4 : block 35 8 0 31 8 31 4 = true := by decide +kernel
theorem k73_5 : block 35 8 0 31 8 35 4 = true := by decide +kernel
theorem k73_6 : block 35 8 1 2 9 2 37 = true := by decide +kernel
theorem k73_7 : block 35 8 1 11 5 11 17 = true := by decide +kernel
theorem k73_8 : block 35 8 1 11 5 28 3 = true := by decide +kernel
theorem k73_9 : block 35 8 1 11 5 31 8 = true := by decide +kernel
theorem k73_10 : block 35 8 1 16 3 16 9 = true := by decide +kernel
theorem k73_11 : block 35 8 1 16 3 25 3 = true := by decide +kernel
theorem k73_12 : block 35 8 1 16 3 28 5 = true := by decide +kernel
theorem k73_13 : block 35 8 1 16 3 33 6 = true := by decide +kernel
theorem k73_14 : block 35 8 1 19 3 19 4 = true := by decide +kernel
theorem k73_15 : block 35 8 1 19 3 23 2 = true := by decide +kernel
theorem k73_16 : block 35 8 1 19 3 25 3 = true := by decide +kernel
theorem k73_17 : block 35 8 1 19 3 28 3 = true := by decide +kernel
theorem k73_18 : block 35 8 1 19 3 31 8 = true := by decide +kernel
theorem k73_19 : block 35 8 1 22 2 22 4 = true := by decide +kernel
theorem k73_20 : block 35 8 1 22 2 26 4 = true := by decide +kernel
theorem k73_21 : block 35 8 1 22 2 30 9 = true := by decide +kernel
theorem k73_22 : block 35 8 1 24 3 24 3 = true := by decide +kernel
theorem k73_23 : block 35 8 1 24 3 27 2 = true := by decide +kernel
theorem k73_24 : block 35 8 1 24 3 29 4 = true := by decide +kernel

/-- The blocks of `S = 35` in this part. -/
def l73_35 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 28, 3, 31, 2), (0, 28, 3, 33, 2), (0, 28, 3, 35, 4), (0, 31, 8, 31, 4), (0, 31, 8, 35, 4), (1, 2, 9, 2, 37),
   (1, 11, 5, 11, 17), (1, 11, 5, 28, 3), (1, 11, 5, 31, 8), (1, 16, 3, 16, 9), (1, 16, 3, 25, 3),
   (1, 16, 3, 28, 5), (1, 16, 3, 33, 6), (1, 19, 3, 19, 4), (1, 19, 3, 23, 2), (1, 19, 3, 25, 3), (1, 19, 3, 28, 3),
   (1, 19, 3, 31, 8), (1, 22, 2, 22, 4), (1, 22, 2, 26, 4), (1, 22, 2, 30, 9), (1, 24, 3, 24, 3), (1, 24, 3, 27, 2),
   (1, 24, 3, 29, 4)]

theorem o73_35 : Ok 35 8 l73_35 :=
  .cons k73_1 <| .cons k73_2 <| .cons k73_3 <| .cons k73_4 <| .cons k73_5 <| .cons k73_6 <| .cons k73_7 <|
  .cons k73_8 <| .cons k73_9 <| .cons k73_10 <| .cons k73_11 <| .cons k73_12 <| .cons k73_13 <| .cons k73_14 <|
  .cons k73_15 <| .cons k73_16 <| .cons k73_17 <| .cons k73_18 <| .cons k73_19 <| .cons k73_20 <| .cons k73_21 <|
  .cons k73_22 <| .cons k73_23 <| .cons k73_24 <| .nil

end VolumeGap.SmallRange
