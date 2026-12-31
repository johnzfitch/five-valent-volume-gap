/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 72.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k72_1 : block 35 8 0 19 1 28 3 = true := by decide +kernel
theorem k72_2 : block 35 8 0 19 1 31 4 = true := by decide +kernel
theorem k72_3 : block 35 8 0 19 1 35 4 = true := by decide +kernel
theorem k72_4 : block 35 8 0 20 1 20 5 = true := by decide +kernel
theorem k72_5 : block 35 8 0 20 1 25 3 = true := by decide +kernel
theorem k72_6 : block 35 8 0 20 1 28 3 = true := by decide +kernel
theorem k72_7 : block 35 8 0 20 1 31 3 = true := by decide +kernel
theorem k72_8 : block 35 8 0 20 1 34 5 = true := by decide +kernel
theorem k72_9 : block 35 8 0 21 1 21 5 = true := by decide +kernel
theorem k72_10 : block 35 8 0 21 1 26 3 = true := by decide +kernel
theorem k72_11 : block 35 8 0 21 1 29 3 = true := by decide +kernel
theorem k72_12 : block 35 8 0 21 1 32 5 = true := by decide +kernel
theorem k72_13 : block 35 8 0 21 1 37 2 = true := by decide +kernel
theorem k72_14 : block 35 8 0 22 1 22 4 = true := by decide +kernel
theorem k72_15 : block 35 8 0 22 1 26 3 = true := by decide +kernel
theorem k72_16 : block 35 8 0 22 1 29 3 = true := by decide +kernel
theorem k72_17 : block 35 8 0 22 1 32 5 = true := by decide +kernel
theorem k72_18 : block 35 8 0 22 1 37 2 = true := by decide +kernel
theorem k72_19 : block 35 8 0 23 1 23 4 = true := by decide +kernel
theorem k72_20 : block 35 8 0 23 1 27 3 = true := by decide +kernel
theorem k72_21 : block 35 8 0 23 1 30 3 = true := by decide +kernel
theorem k72_22 : block 35 8 0 23 1 33 6 = true := by decide +kernel
theorem k72_23 : block 35 8 0 24 2 24 3 = true := by decide +kernel
theorem k72_24 : block 35 8 0 24 2 27 2 = true := by decide +kernel
theorem k72_25 : block 35 8 0 24 2 29 2 = true := by decide +kernel
theorem k72_26 : block 35 8 0 24 2 31 2 = true := by decide +kernel
theorem k72_27 : block 35 8 0 24 2 33 2 = true := by decide +kernel
theorem k72_28 : block 35 8 0 24 2 35 4 = true := by decide +kernel
theorem k72_29 : block 35 8 0 26 2 26 3 = true := by decide +kernel
theorem k72_30 : block 35 8 0 26 2 29 2 = true := by decide +kernel
theorem k72_31 : block 35 8 0 26 2 31 2 = true := by decide +kernel
theorem k72_32 : block 35 8 0 26 2 33 2 = true := by decide +kernel
theorem k72_33 : block 35 8 0 26 2 35 4 = true := by decide +kernel
theorem k72_34 : block 35 8 0 28 3 28 3 = true := by decide +kernel

/-- The blocks of `S = 35` in this part. -/
def l72_35 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 19, 1, 28, 3), (0, 19, 1, 31, 4), (0, 19, 1, 35, 4), (0, 20, 1, 20, 5), (0, 20, 1, 25, 3), (0, 20, 1, 28, 3),
   (0, 20, 1, 31, 3), (0, 20, 1, 34, 5), (0, 21, 1, 21, 5), (0, 21, 1, 26, 3), (0, 21, 1, 29, 3), (0, 21, 1, 32, 5),
   (0, 21, 1, 37, 2), (0, 22, 1, 22, 4), (0, 22, 1, 26, 3), (0, 22, 1, 29, 3), (0, 22, 1, 32, 5), (0, 22, 1, 37, 2),
   (0, 23, 1, 23, 4), (0, 23, 1, 27, 3), (0, 23, 1, 30, 3), (0, 23, 1, 33, 6), (0, 24, 2, 24, 3), (0, 24, 2, 27, 2),
   (0, 24, 2, 29, 2), (0, 24, 2, 31, 2), (0, 24, 2, 33, 2), (0, 24, 2, 35, 4), (0, 26, 2, 26, 3), (0, 26, 2, 29, 2),
   (0, 26, 2, 31, 2), (0, 26, 2, 33, 2), (0, 26, 2, 35, 4), (0, 28, 3, 28, 3)]

theorem o72_35 : Ok 35 8 l72_35 :=
  .cons k72_1 <| .cons k72_2 <| .cons k72_3 <| .cons k72_4 <| .cons k72_5 <| .cons k72_6 <| .cons k72_7 <|
  .cons k72_8 <| .cons k72_9 <| .cons k72_10 <| .cons k72_11 <| .cons k72_12 <| .cons k72_13 <| .cons k72_14 <|
  .cons k72_15 <| .cons k72_16 <| .cons k72_17 <| .cons k72_18 <| .cons k72_19 <| .cons k72_20 <| .cons k72_21 <|
  .cons k72_22 <| .cons k72_23 <| .cons k72_24 <| .cons k72_25 <| .cons k72_26 <| .cons k72_27 <| .cons k72_28 <|
  .cons k72_29 <| .cons k72_30 <| .cons k72_31 <| .cons k72_32 <| .cons k72_33 <| .cons k72_34 <| .nil

end VolumeGap.SmallRange
