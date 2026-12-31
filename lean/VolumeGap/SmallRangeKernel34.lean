/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 34.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k34_1 : block 23 7 0 19 2 24 2 = true := by decide +kernel
theorem k34_2 : block 23 7 0 19 2 26 2 = true := by decide +kernel
theorem k34_3 : block 23 7 0 19 2 28 2 = true := by decide +kernel
theorem k34_4 : block 23 7 0 19 2 30 2 = true := by decide +kernel
theorem k34_5 : block 23 7 0 19 2 32 3 = true := by decide +kernel
theorem k34_6 : block 23 7 0 19 2 35 4 = true := by decide +kernel
theorem k34_7 : block 23 7 0 21 2 21 4 = true := by decide +kernel
theorem k34_8 : block 23 7 0 21 2 25 2 = true := by decide +kernel
theorem k34_9 : block 23 7 0 21 2 27 2 = true := by decide +kernel
theorem k34_10 : block 23 7 0 21 2 29 2 = true := by decide +kernel
theorem k34_11 : block 23 7 0 21 2 31 3 = true := by decide +kernel
theorem k34_12 : block 23 7 0 21 2 34 5 = true := by decide +kernel
theorem k34_13 : block 23 7 0 23 2 23 4 = true := by decide +kernel
theorem k34_14 : block 23 7 0 23 2 27 3 = true := by decide +kernel
theorem k34_15 : block 23 7 0 23 2 30 3 = true := by decide +kernel
theorem k34_16 : block 23 7 0 23 2 33 6 = true := by decide +kernel
theorem k34_17 : block 23 7 0 25 2 25 4 = true := by decide +kernel
theorem k34_18 : block 23 7 0 25 2 29 3 = true := by decide +kernel
theorem k34_19 : block 23 7 0 25 2 32 5 = true := by decide +kernel
theorem k34_20 : block 23 7 0 25 2 37 2 = true := by decide +kernel
theorem k34_21 : block 23 7 0 27 2 27 5 = true := by decide +kernel
theorem k34_22 : block 23 7 0 27 2 32 7 = true := by decide +kernel
theorem k34_23 : block 23 7 0 29 3 29 5 = true := by decide +kernel
theorem k34_24 : block 23 7 0 29 3 34 5 = true := by decide +kernel
theorem k34_25 : block 23 7 0 32 7 32 7 = true := by decide +kernel
theorem k34_26 : block 23 7 1 2 7 2 21 = true := by decide +kernel
theorem k34_27 : block 23 7 1 2 7 23 3 = true := by decide +kernel
theorem k34_28 : block 23 7 1 2 7 26 3 = true := by decide +kernel
theorem k34_29 : block 23 7 1 2 7 29 10 = true := by decide +kernel

/-- The blocks of `S = 23` in this part. -/
def l34_23 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 19, 2, 24, 2), (0, 19, 2, 26, 2), (0, 19, 2, 28, 2), (0, 19, 2, 30, 2), (0, 19, 2, 32, 3), (0, 19, 2, 35, 4),
   (0, 21, 2, 21, 4), (0, 21, 2, 25, 2), (0, 21, 2, 27, 2), (0, 21, 2, 29, 2), (0, 21, 2, 31, 3), (0, 21, 2, 34, 5),
   (0, 23, 2, 23, 4), (0, 23, 2, 27, 3), (0, 23, 2, 30, 3), (0, 23, 2, 33, 6), (0, 25, 2, 25, 4), (0, 25, 2, 29, 3),
   (0, 25, 2, 32, 5), (0, 25, 2, 37, 2), (0, 27, 2, 27, 5), (0, 27, 2, 32, 7), (0, 29, 3, 29, 5), (0, 29, 3, 34, 5),
   (0, 32, 7, 32, 7), (1, 2, 7, 2, 21), (1, 2, 7, 23, 3), (1, 2, 7, 26, 3), (1, 2, 7, 29, 10)]

theorem o34_23 : Ok 23 7 l34_23 :=
  .cons k34_1 <| .cons k34_2 <| .cons k34_3 <| .cons k34_4 <| .cons k34_5 <| .cons k34_6 <| .cons k34_7 <|
  .cons k34_8 <| .cons k34_9 <| .cons k34_10 <| .cons k34_11 <| .cons k34_12 <| .cons k34_13 <| .cons k34_14 <|
  .cons k34_15 <| .cons k34_16 <| .cons k34_17 <| .cons k34_18 <| .cons k34_19 <| .cons k34_20 <| .cons k34_21 <|
  .cons k34_22 <| .cons k34_23 <| .cons k34_24 <| .cons k34_25 <| .cons k34_26 <| .cons k34_27 <| .cons k34_28 <|
  .cons k34_29 <| .nil

end VolumeGap.SmallRange
