/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 17.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k17_1 : block 17 6 0 2 4 2 15 = true := by decide +kernel
theorem k17_2 : block 17 6 0 2 4 17 4 = true := by decide +kernel
theorem k17_3 : block 17 6 0 2 4 21 3 = true := by decide +kernel
theorem k17_4 : block 17 6 0 2 4 24 2 = true := by decide +kernel
theorem k17_5 : block 17 6 0 2 4 26 2 = true := by decide +kernel
theorem k17_6 : block 17 6 0 2 4 28 3 = true := by decide +kernel
theorem k17_7 : block 17 6 0 2 4 31 8 = true := by decide +kernel
theorem k17_8 : block 17 6 0 6 3 6 12 = true := by decide +kernel
theorem k17_9 : block 17 6 0 6 3 18 4 = true := by decide +kernel
theorem k17_10 : block 17 6 0 6 3 22 2 = true := by decide +kernel
theorem k17_11 : block 17 6 0 6 3 24 2 = true := by decide +kernel
theorem k17_12 : block 17 6 0 6 3 26 2 = true := by decide +kernel
theorem k17_13 : block 17 6 0 6 3 28 2 = true := by decide +kernel
theorem k17_14 : block 17 6 0 6 3 30 5 = true := by decide +kernel
theorem k17_15 : block 17 6 0 6 3 35 4 = true := by decide +kernel
theorem k17_16 : block 17 6 0 9 2 9 10 = true := by decide +kernel
theorem k17_17 : block 17 6 0 9 2 19 4 = true := by decide +kernel
theorem k17_18 : block 17 6 0 9 2 23 4 = true := by decide +kernel
theorem k17_19 : block 17 6 0 9 2 27 2 = true := by decide +kernel
theorem k17_20 : block 17 6 0 9 2 29 3 = true := by decide +kernel
theorem k17_21 : block 17 6 0 9 2 32 7 = true := by decide +kernel
theorem k17_22 : block 17 6 0 11 2 11 7 = true := by decide +kernel
theorem k17_23 : block 17 6 0 11 2 18 4 = true := by decide +kernel
theorem k17_24 : block 17 6 0 11 2 22 3 = true := by decide +kernel
theorem k17_25 : block 17 6 0 11 2 25 4 = true := by decide +kernel
theorem k17_26 : block 17 6 0 11 2 29 4 = true := by decide +kernel

/-- The blocks of `S = 17` in this part. -/
def l17_17 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 15), (0, 2, 4, 17, 4), (0, 2, 4, 21, 3), (0, 2, 4, 24, 2), (0, 2, 4, 26, 2), (0, 2, 4, 28, 3),
   (0, 2, 4, 31, 8), (0, 6, 3, 6, 12), (0, 6, 3, 18, 4), (0, 6, 3, 22, 2), (0, 6, 3, 24, 2), (0, 6, 3, 26, 2),
   (0, 6, 3, 28, 2), (0, 6, 3, 30, 5), (0, 6, 3, 35, 4), (0, 9, 2, 9, 10), (0, 9, 2, 19, 4), (0, 9, 2, 23, 4),
   (0, 9, 2, 27, 2), (0, 9, 2, 29, 3), (0, 9, 2, 32, 7), (0, 11, 2, 11, 7), (0, 11, 2, 18, 4), (0, 11, 2, 22, 3),
   (0, 11, 2, 25, 4), (0, 11, 2, 29, 4)]

theorem o17_17 : Ok 17 6 l17_17 :=
  .cons k17_1 <| .cons k17_2 <| .cons k17_3 <| .cons k17_4 <| .cons k17_5 <| .cons k17_6 <| .cons k17_7 <|
  .cons k17_8 <| .cons k17_9 <| .cons k17_10 <| .cons k17_11 <| .cons k17_12 <| .cons k17_13 <| .cons k17_14 <|
  .cons k17_15 <| .cons k17_16 <| .cons k17_17 <| .cons k17_18 <| .cons k17_19 <| .cons k17_20 <| .cons k17_21 <|
  .cons k17_22 <| .cons k17_23 <| .cons k17_24 <| .cons k17_25 <| .cons k17_26 <| .nil

end VolumeGap.SmallRange
