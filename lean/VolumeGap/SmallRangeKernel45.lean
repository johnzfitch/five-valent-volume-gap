/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 45.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k45_1 : block 27 7 0 14 1 14 9 = true := by decide +kernel
theorem k45_2 : block 27 7 0 14 1 23 4 = true := by decide +kernel
theorem k45_3 : block 27 7 0 14 1 27 4 = true := by decide +kernel
theorem k45_4 : block 27 7 0 14 1 31 8 = true := by decide +kernel
theorem k45_5 : block 27 7 0 15 2 15 5 = true := by decide +kernel
theorem k45_6 : block 27 7 0 15 2 20 2 = true := by decide +kernel
theorem k45_7 : block 27 7 0 15 2 22 2 = true := by decide +kernel
theorem k45_8 : block 27 7 0 15 2 24 2 = true := by decide +kernel
theorem k45_9 : block 27 7 0 15 2 26 2 = true := by decide +kernel
theorem k45_10 : block 27 7 0 15 2 28 2 = true := by decide +kernel
theorem k45_11 : block 27 7 0 15 2 30 2 = true := by decide +kernel
theorem k45_12 : block 27 7 0 15 2 32 3 = true := by decide +kernel
theorem k45_13 : block 27 7 0 15 2 35 4 = true := by decide +kernel
theorem k45_14 : block 27 7 0 17 2 17 4 = true := by decide +kernel
theorem k45_15 : block 27 7 0 17 2 21 2 = true := by decide +kernel
theorem k45_16 : block 27 7 0 17 2 23 2 = true := by decide +kernel
theorem k45_17 : block 27 7 0 17 2 25 2 = true := by decide +kernel
theorem k45_18 : block 27 7 0 17 2 27 2 = true := by decide +kernel
theorem k45_19 : block 27 7 0 17 2 29 2 = true := by decide +kernel
theorem k45_20 : block 27 7 0 17 2 31 2 = true := by decide +kernel
theorem k45_21 : block 27 7 0 17 2 33 3 = true := by decide +kernel
theorem k45_22 : block 27 7 0 17 2 36 3 = true := by decide +kernel
theorem k45_23 : block 27 7 0 19 2 19 3 = true := by decide +kernel
theorem k45_24 : block 27 7 0 19 2 22 2 = true := by decide +kernel
theorem k45_25 : block 27 7 0 19 2 24 2 = true := by decide +kernel
theorem k45_26 : block 27 7 0 19 2 26 2 = true := by decide +kernel
theorem k45_27 : block 27 7 0 19 2 28 2 = true := by decide +kernel
theorem k45_28 : block 27 7 0 19 2 30 2 = true := by decide +kernel

/-- The blocks of `S = 27` in this part. -/
def l45_27 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 14, 1, 14, 9), (0, 14, 1, 23, 4), (0, 14, 1, 27, 4), (0, 14, 1, 31, 8), (0, 15, 2, 15, 5), (0, 15, 2, 20, 2),
   (0, 15, 2, 22, 2), (0, 15, 2, 24, 2), (0, 15, 2, 26, 2), (0, 15, 2, 28, 2), (0, 15, 2, 30, 2), (0, 15, 2, 32, 3),
   (0, 15, 2, 35, 4), (0, 17, 2, 17, 4), (0, 17, 2, 21, 2), (0, 17, 2, 23, 2), (0, 17, 2, 25, 2), (0, 17, 2, 27, 2),
   (0, 17, 2, 29, 2), (0, 17, 2, 31, 2), (0, 17, 2, 33, 3), (0, 17, 2, 36, 3), (0, 19, 2, 19, 3), (0, 19, 2, 22, 2),
   (0, 19, 2, 24, 2), (0, 19, 2, 26, 2), (0, 19, 2, 28, 2), (0, 19, 2, 30, 2)]

theorem o45_27 : Ok 27 7 l45_27 :=
  .cons k45_1 <| .cons k45_2 <| .cons k45_3 <| .cons k45_4 <| .cons k45_5 <| .cons k45_6 <| .cons k45_7 <|
  .cons k45_8 <| .cons k45_9 <| .cons k45_10 <| .cons k45_11 <| .cons k45_12 <| .cons k45_13 <| .cons k45_14 <|
  .cons k45_15 <| .cons k45_16 <| .cons k45_17 <| .cons k45_18 <| .cons k45_19 <| .cons k45_20 <| .cons k45_21 <|
  .cons k45_22 <| .cons k45_23 <| .cons k45_24 <| .cons k45_25 <| .cons k45_26 <| .cons k45_27 <| .cons k45_28 <| .nil

end VolumeGap.SmallRange
