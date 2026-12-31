/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 23.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k23_1 : block 19 6 0 15 2 23 2 = true := by decide +kernel
theorem k23_2 : block 19 6 0 15 2 25 2 = true := by decide +kernel
theorem k23_3 : block 19 6 0 15 2 27 3 = true := by decide +kernel
theorem k23_4 : block 19 6 0 15 2 30 3 = true := by decide +kernel
theorem k23_5 : block 19 6 0 15 2 33 6 = true := by decide +kernel
theorem k23_6 : block 19 6 0 17 2 17 4 = true := by decide +kernel
theorem k23_7 : block 19 6 0 17 2 21 3 = true := by decide +kernel
theorem k23_8 : block 19 6 0 17 2 24 3 = true := by decide +kernel
theorem k23_9 : block 19 6 0 17 2 27 3 = true := by decide +kernel
theorem k23_10 : block 19 6 0 17 2 30 3 = true := by decide +kernel
theorem k23_11 : block 19 6 0 17 2 33 6 = true := by decide +kernel
theorem k23_12 : block 19 6 0 19 2 19 4 = true := by decide +kernel
theorem k23_13 : block 19 6 0 19 2 23 3 = true := by decide +kernel
theorem k23_14 : block 19 6 0 19 2 26 3 = true := by decide +kernel
theorem k23_15 : block 19 6 0 19 2 29 3 = true := by decide +kernel
theorem k23_16 : block 19 6 0 19 2 32 7 = true := by decide +kernel
theorem k23_17 : block 19 6 0 21 2 21 4 = true := by decide +kernel
theorem k23_18 : block 19 6 0 21 2 25 3 = true := by decide +kernel
theorem k23_19 : block 19 6 0 21 2 28 3 = true := by decide +kernel
theorem k23_20 : block 19 6 0 21 2 31 4 = true := by decide +kernel
theorem k23_21 : block 19 6 0 21 2 35 4 = true := by decide +kernel
theorem k23_22 : block 19 6 0 23 2 23 5 = true := by decide +kernel
theorem k23_23 : block 19 6 0 23 2 28 4 = true := by decide +kernel
theorem k23_24 : block 19 6 0 23 2 32 7 = true := by decide +kernel
theorem k23_25 : block 19 6 0 25 2 25 5 = true := by decide +kernel
theorem k23_26 : block 19 6 0 25 2 30 5 = true := by decide +kernel
theorem k23_27 : block 19 6 0 25 2 35 4 = true := by decide +kernel
theorem k23_28 : block 19 6 0 27 2 27 6 = true := by decide +kernel

/-- The blocks of `S = 19` in this part. -/
def l23_19 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 15, 2, 23, 2), (0, 15, 2, 25, 2), (0, 15, 2, 27, 3), (0, 15, 2, 30, 3), (0, 15, 2, 33, 6), (0, 17, 2, 17, 4),
   (0, 17, 2, 21, 3), (0, 17, 2, 24, 3), (0, 17, 2, 27, 3), (0, 17, 2, 30, 3), (0, 17, 2, 33, 6), (0, 19, 2, 19, 4),
   (0, 19, 2, 23, 3), (0, 19, 2, 26, 3), (0, 19, 2, 29, 3), (0, 19, 2, 32, 7), (0, 21, 2, 21, 4), (0, 21, 2, 25, 3),
   (0, 21, 2, 28, 3), (0, 21, 2, 31, 4), (0, 21, 2, 35, 4), (0, 23, 2, 23, 5), (0, 23, 2, 28, 4), (0, 23, 2, 32, 7),
   (0, 25, 2, 25, 5), (0, 25, 2, 30, 5), (0, 25, 2, 35, 4), (0, 27, 2, 27, 6)]

theorem o23_19 : Ok 19 6 l23_19 :=
  .cons k23_1 <| .cons k23_2 <| .cons k23_3 <| .cons k23_4 <| .cons k23_5 <| .cons k23_6 <| .cons k23_7 <|
  .cons k23_8 <| .cons k23_9 <| .cons k23_10 <| .cons k23_11 <| .cons k23_12 <| .cons k23_13 <| .cons k23_14 <|
  .cons k23_15 <| .cons k23_16 <| .cons k23_17 <| .cons k23_18 <| .cons k23_19 <| .cons k23_20 <| .cons k23_21 <|
  .cons k23_22 <| .cons k23_23 <| .cons k23_24 <| .cons k23_25 <| .cons k23_26 <| .cons k23_27 <| .cons k23_28 <| .nil

end VolumeGap.SmallRange
