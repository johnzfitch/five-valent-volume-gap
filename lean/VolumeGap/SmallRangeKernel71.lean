/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 71.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k71_1 : block 35 8 0 11 2 31 3 = true := by decide +kernel
theorem k71_2 : block 35 8 0 11 2 34 5 = true := by decide +kernel
theorem k71_3 : block 35 8 0 13 2 13 9 = true := by decide +kernel
theorem k71_4 : block 35 8 0 13 2 22 3 = true := by decide +kernel
theorem k71_5 : block 35 8 0 13 2 25 2 = true := by decide +kernel
theorem k71_6 : block 35 8 0 13 2 27 2 = true := by decide +kernel
theorem k71_7 : block 35 8 0 13 2 29 2 = true := by decide +kernel
theorem k71_8 : block 35 8 0 13 2 31 2 = true := by decide +kernel
theorem k71_9 : block 35 8 0 13 2 33 3 = true := by decide +kernel
theorem k71_10 : block 35 8 0 13 2 36 3 = true := by decide +kernel
theorem k71_11 : block 35 8 0 15 2 15 7 = true := by decide +kernel
theorem k71_12 : block 35 8 0 15 2 22 3 = true := by decide +kernel
theorem k71_13 : block 35 8 0 15 2 25 2 = true := by decide +kernel
theorem k71_14 : block 35 8 0 15 2 27 2 = true := by decide +kernel
theorem k71_15 : block 35 8 0 15 2 29 2 = true := by decide +kernel
theorem k71_16 : block 35 8 0 15 2 31 2 = true := by decide +kernel
theorem k71_17 : block 35 8 0 15 2 33 2 = true := by decide +kernel
theorem k71_18 : block 35 8 0 15 2 35 4 = true := by decide +kernel
theorem k71_19 : block 35 8 0 17 1 17 8 = true := by decide +kernel
theorem k71_20 : block 35 8 0 17 1 25 4 = true := by decide +kernel
theorem k71_21 : block 35 8 0 17 1 29 4 = true := by decide +kernel
theorem k71_22 : block 35 8 0 17 1 33 6 = true := by decide +kernel
theorem k71_23 : block 35 8 0 18 1 18 7 = true := by decide +kernel
theorem k71_24 : block 35 8 0 18 1 25 3 = true := by decide +kernel
theorem k71_25 : block 35 8 0 18 1 28 3 = true := by decide +kernel
theorem k71_26 : block 35 8 0 18 1 31 4 = true := by decide +kernel
theorem k71_27 : block 35 8 0 18 1 35 4 = true := by decide +kernel
theorem k71_28 : block 35 8 0 19 1 19 6 = true := by decide +kernel
theorem k71_29 : block 35 8 0 19 1 25 3 = true := by decide +kernel

/-- The blocks of `S = 35` in this part. -/
def l71_35 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 11, 2, 31, 3), (0, 11, 2, 34, 5), (0, 13, 2, 13, 9), (0, 13, 2, 22, 3), (0, 13, 2, 25, 2), (0, 13, 2, 27, 2),
   (0, 13, 2, 29, 2), (0, 13, 2, 31, 2), (0, 13, 2, 33, 3), (0, 13, 2, 36, 3), (0, 15, 2, 15, 7), (0, 15, 2, 22, 3),
   (0, 15, 2, 25, 2), (0, 15, 2, 27, 2), (0, 15, 2, 29, 2), (0, 15, 2, 31, 2), (0, 15, 2, 33, 2), (0, 15, 2, 35, 4),
   (0, 17, 1, 17, 8), (0, 17, 1, 25, 4), (0, 17, 1, 29, 4), (0, 17, 1, 33, 6), (0, 18, 1, 18, 7), (0, 18, 1, 25, 3),
   (0, 18, 1, 28, 3), (0, 18, 1, 31, 4), (0, 18, 1, 35, 4), (0, 19, 1, 19, 6), (0, 19, 1, 25, 3)]

theorem o71_35 : Ok 35 8 l71_35 :=
  .cons k71_1 <| .cons k71_2 <| .cons k71_3 <| .cons k71_4 <| .cons k71_5 <| .cons k71_6 <| .cons k71_7 <|
  .cons k71_8 <| .cons k71_9 <| .cons k71_10 <| .cons k71_11 <| .cons k71_12 <| .cons k71_13 <| .cons k71_14 <|
  .cons k71_15 <| .cons k71_16 <| .cons k71_17 <| .cons k71_18 <| .cons k71_19 <| .cons k71_20 <| .cons k71_21 <|
  .cons k71_22 <| .cons k71_23 <| .cons k71_24 <| .cons k71_25 <| .cons k71_26 <| .cons k71_27 <| .cons k71_28 <|
  .cons k71_29 <| .nil

end VolumeGap.SmallRange
