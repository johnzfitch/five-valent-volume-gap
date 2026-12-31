/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 52.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k52_1 : block 29 8 0 18 1 18 5 = true := by decide +kernel
theorem k52_2 : block 29 8 0 18 1 23 4 = true := by decide +kernel
theorem k52_3 : block 29 8 0 18 1 27 3 = true := by decide +kernel
theorem k52_4 : block 29 8 0 18 1 30 4 = true := by decide +kernel
theorem k52_5 : block 29 8 0 18 1 34 5 = true := by decide +kernel
theorem k52_6 : block 29 8 0 19 1 19 5 = true := by decide +kernel
theorem k52_7 : block 29 8 0 19 1 24 3 = true := by decide +kernel
theorem k52_8 : block 29 8 0 19 1 27 3 = true := by decide +kernel
theorem k52_9 : block 29 8 0 19 1 30 4 = true := by decide +kernel
theorem k52_10 : block 29 8 0 19 1 34 5 = true := by decide +kernel
theorem k52_11 : block 29 8 0 20 1 20 5 = true := by decide +kernel
theorem k52_12 : block 29 8 0 20 1 25 3 = true := by decide +kernel
theorem k52_13 : block 29 8 0 20 1 28 3 = true := by decide +kernel
theorem k52_14 : block 29 8 0 20 1 31 4 = true := by decide +kernel
theorem k52_15 : block 29 8 0 20 1 35 4 = true := by decide +kernel
theorem k52_16 : block 29 8 0 21 2 21 3 = true := by decide +kernel
theorem k52_17 : block 29 8 0 21 2 24 2 = true := by decide +kernel
theorem k52_18 : block 29 8 0 21 2 26 2 = true := by decide +kernel
theorem k52_19 : block 29 8 0 21 2 28 2 = true := by decide +kernel
theorem k52_20 : block 29 8 0 21 2 30 2 = true := by decide +kernel
theorem k52_21 : block 29 8 0 21 2 32 2 = true := by decide +kernel
theorem k52_22 : block 29 8 0 21 2 34 5 = true := by decide +kernel
theorem k52_23 : block 29 8 0 23 2 23 3 = true := by decide +kernel
theorem k52_24 : block 29 8 0 23 2 26 2 = true := by decide +kernel
theorem k52_25 : block 29 8 0 23 2 28 2 = true := by decide +kernel
theorem k52_26 : block 29 8 0 23 2 30 2 = true := by decide +kernel
theorem k52_27 : block 29 8 0 23 2 32 2 = true := by decide +kernel
theorem k52_28 : block 29 8 0 23 2 34 5 = true := by decide +kernel
theorem k52_29 : block 29 8 0 25 2 25 3 = true := by decide +kernel
theorem k52_30 : block 29 8 0 25 2 28 2 = true := by decide +kernel
theorem k52_31 : block 29 8 0 25 2 30 2 = true := by decide +kernel

/-- The blocks of `S = 29` in this part. -/
def l52_29 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 18, 1, 18, 5), (0, 18, 1, 23, 4), (0, 18, 1, 27, 3), (0, 18, 1, 30, 4), (0, 18, 1, 34, 5), (0, 19, 1, 19, 5),
   (0, 19, 1, 24, 3), (0, 19, 1, 27, 3), (0, 19, 1, 30, 4), (0, 19, 1, 34, 5), (0, 20, 1, 20, 5), (0, 20, 1, 25, 3),
   (0, 20, 1, 28, 3), (0, 20, 1, 31, 4), (0, 20, 1, 35, 4), (0, 21, 2, 21, 3), (0, 21, 2, 24, 2), (0, 21, 2, 26, 2),
   (0, 21, 2, 28, 2), (0, 21, 2, 30, 2), (0, 21, 2, 32, 2), (0, 21, 2, 34, 5), (0, 23, 2, 23, 3), (0, 23, 2, 26, 2),
   (0, 23, 2, 28, 2), (0, 23, 2, 30, 2), (0, 23, 2, 32, 2), (0, 23, 2, 34, 5), (0, 25, 2, 25, 3), (0, 25, 2, 28, 2),
   (0, 25, 2, 30, 2)]

theorem o52_29 : Ok 29 8 l52_29 :=
  .cons k52_1 <| .cons k52_2 <| .cons k52_3 <| .cons k52_4 <| .cons k52_5 <| .cons k52_6 <| .cons k52_7 <|
  .cons k52_8 <| .cons k52_9 <| .cons k52_10 <| .cons k52_11 <| .cons k52_12 <| .cons k52_13 <| .cons k52_14 <|
  .cons k52_15 <| .cons k52_16 <| .cons k52_17 <| .cons k52_18 <| .cons k52_19 <| .cons k52_20 <| .cons k52_21 <|
  .cons k52_22 <| .cons k52_23 <| .cons k52_24 <| .cons k52_25 <| .cons k52_26 <| .cons k52_27 <| .cons k52_28 <|
  .cons k52_29 <| .cons k52_30 <| .cons k52_31 <| .nil

end VolumeGap.SmallRange
