/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 63.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k63_1 : block 32 8 0 25 3 35 4 = true := by decide +kernel
theorem k63_2 : block 32 8 0 28 3 28 6 = true := by decide +kernel
theorem k63_3 : block 32 8 0 28 3 34 5 = true := by decide +kernel
theorem k63_4 : block 32 8 0 31 8 31 8 = true := by decide +kernel
theorem k63_5 : block 33 8 0 2 4 2 13 = true := by decide +kernel
theorem k63_6 : block 33 8 0 2 4 15 4 = true := by decide +kernel
theorem k63_7 : block 33 8 0 2 4 19 3 = true := by decide +kernel
theorem k63_8 : block 33 8 0 2 4 22 2 = true := by decide +kernel
theorem k63_9 : block 33 8 0 2 4 24 2 = true := by decide +kernel
theorem k63_10 : block 33 8 0 2 4 26 2 = true := by decide +kernel
theorem k63_11 : block 33 8 0 2 4 28 2 = true := by decide +kernel
theorem k63_12 : block 33 8 0 2 4 30 3 = true := by decide +kernel
theorem k63_13 : block 33 8 0 2 4 33 6 = true := by decide +kernel
theorem k63_14 : block 33 8 0 6 2 6 11 = true := by decide +kernel
theorem k63_15 : block 33 8 0 6 2 17 4 = true := by decide +kernel
theorem k63_16 : block 33 8 0 6 2 21 3 = true := by decide +kernel
theorem k63_17 : block 33 8 0 6 2 24 3 = true := by decide +kernel
theorem k63_18 : block 33 8 0 6 2 27 3 = true := by decide +kernel
theorem k63_19 : block 33 8 0 6 2 30 2 = true := by decide +kernel
theorem k63_20 : block 33 8 0 6 2 32 7 = true := by decide +kernel
theorem k63_21 : block 33 8 0 8 3 8 10 = true := by decide +kernel
theorem k63_22 : block 33 8 0 8 3 18 4 = true := by decide +kernel
theorem k63_23 : block 33 8 0 8 3 22 2 = true := by decide +kernel
theorem k63_24 : block 33 8 0 8 3 24 1 = true := by decide +kernel
theorem k63_25 : block 33 8 0 8 3 25 2 = true := by decide +kernel
theorem k63_26 : block 33 8 0 8 3 27 1 = true := by decide +kernel
theorem k63_27 : block 33 8 0 8 3 28 2 = true := by decide +kernel
theorem k63_28 : block 33 8 0 8 3 30 2 = true := by decide +kernel

/-- The blocks of `S = 32` in this part. -/
def l63_32 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 25, 3, 35, 4), (0, 28, 3, 28, 6), (0, 28, 3, 34, 5), (0, 31, 8, 31, 8)]

theorem o63_32 : Ok 32 8 l63_32 :=
  .cons k63_1 <| .cons k63_2 <| .cons k63_3 <| .cons k63_4 <| .nil

/-- The blocks of `S = 33` in this part. -/
def l63_33 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 13), (0, 2, 4, 15, 4), (0, 2, 4, 19, 3), (0, 2, 4, 22, 2), (0, 2, 4, 24, 2), (0, 2, 4, 26, 2),
   (0, 2, 4, 28, 2), (0, 2, 4, 30, 3), (0, 2, 4, 33, 6), (0, 6, 2, 6, 11), (0, 6, 2, 17, 4), (0, 6, 2, 21, 3),
   (0, 6, 2, 24, 3), (0, 6, 2, 27, 3), (0, 6, 2, 30, 2), (0, 6, 2, 32, 7), (0, 8, 3, 8, 10), (0, 8, 3, 18, 4),
   (0, 8, 3, 22, 2), (0, 8, 3, 24, 1), (0, 8, 3, 25, 2), (0, 8, 3, 27, 1), (0, 8, 3, 28, 2), (0, 8, 3, 30, 2)]

theorem o63_33 : Ok 33 8 l63_33 :=
  .cons k63_5 <| .cons k63_6 <| .cons k63_7 <| .cons k63_8 <| .cons k63_9 <| .cons k63_10 <| .cons k63_11 <|
  .cons k63_12 <| .cons k63_13 <| .cons k63_14 <| .cons k63_15 <| .cons k63_16 <| .cons k63_17 <| .cons k63_18 <|
  .cons k63_19 <| .cons k63_20 <| .cons k63_21 <| .cons k63_22 <| .cons k63_23 <| .cons k63_24 <| .cons k63_25 <|
  .cons k63_26 <| .cons k63_27 <| .cons k63_28 <| .nil

end VolumeGap.SmallRange
