/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 60.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k60_1 : block 31 8 1 9 6 25 3 = true := by decide +kernel
theorem k60_2 : block 31 8 1 9 6 28 3 = true := by decide +kernel
theorem k60_3 : block 31 8 1 9 6 31 8 = true := by decide +kernel
theorem k60_4 : block 31 8 1 15 3 15 7 = true := by decide +kernel
theorem k60_5 : block 31 8 1 15 3 22 3 = true := by decide +kernel
theorem k60_6 : block 31 8 1 15 3 25 3 = true := by decide +kernel
theorem k60_7 : block 31 8 1 15 3 28 5 = true := by decide +kernel
theorem k60_8 : block 31 8 1 15 3 33 6 = true := by decide +kernel
theorem k60_9 : block 31 8 1 18 3 18 4 = true := by decide +kernel
theorem k60_10 : block 31 8 1 18 3 22 2 = true := by decide +kernel
theorem k60_11 : block 31 8 1 18 3 24 3 = true := by decide +kernel
theorem k60_12 : block 31 8 1 18 3 27 4 = true := by decide +kernel
theorem k60_13 : block 31 8 1 18 3 31 8 = true := by decide +kernel
theorem k60_14 : block 31 8 1 21 2 21 4 = true := by decide +kernel
theorem k60_15 : block 31 8 1 21 2 25 4 = true := by decide +kernel
theorem k60_16 : block 31 8 1 21 2 29 10 = true := by decide +kernel
theorem k60_17 : block 31 8 1 23 3 23 3 = true := by decide +kernel
theorem k60_18 : block 31 8 1 23 3 26 2 = true := by decide +kernel
theorem k60_19 : block 31 8 1 23 3 28 3 = true := by decide +kernel
theorem k60_20 : block 31 8 1 23 3 31 8 = true := by decide +kernel
theorem k60_21 : block 31 8 1 26 3 26 5 = true := by decide +kernel
theorem k60_22 : block 31 8 1 26 3 31 8 = true := by decide +kernel
theorem k60_23 : block 31 8 1 29 3 29 10 = true := by decide +kernel
theorem k60_24 : block 31 8 1 32 7 32 7 = true := by decide +kernel
theorem k60_25 : block 32 8 0 2 4 2 13 = true := by decide +kernel
theorem k60_26 : block 32 8 0 2 4 15 4 = true := by decide +kernel

/-- The blocks of `S = 31` in this part. -/
def l60_31 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 9, 6, 25, 3), (1, 9, 6, 28, 3), (1, 9, 6, 31, 8), (1, 15, 3, 15, 7), (1, 15, 3, 22, 3), (1, 15, 3, 25, 3),
   (1, 15, 3, 28, 5), (1, 15, 3, 33, 6), (1, 18, 3, 18, 4), (1, 18, 3, 22, 2), (1, 18, 3, 24, 3), (1, 18, 3, 27, 4),
   (1, 18, 3, 31, 8), (1, 21, 2, 21, 4), (1, 21, 2, 25, 4), (1, 21, 2, 29, 10), (1, 23, 3, 23, 3),
   (1, 23, 3, 26, 2), (1, 23, 3, 28, 3), (1, 23, 3, 31, 8), (1, 26, 3, 26, 5), (1, 26, 3, 31, 8),
   (1, 29, 3, 29, 10), (1, 32, 7, 32, 7)]

theorem o60_31 : Ok 31 8 l60_31 :=
  .cons k60_1 <| .cons k60_2 <| .cons k60_3 <| .cons k60_4 <| .cons k60_5 <| .cons k60_6 <| .cons k60_7 <|
  .cons k60_8 <| .cons k60_9 <| .cons k60_10 <| .cons k60_11 <| .cons k60_12 <| .cons k60_13 <| .cons k60_14 <|
  .cons k60_15 <| .cons k60_16 <| .cons k60_17 <| .cons k60_18 <| .cons k60_19 <| .cons k60_20 <| .cons k60_21 <|
  .cons k60_22 <| .cons k60_23 <| .cons k60_24 <| .nil

/-- The blocks of `S = 32` in this part. -/
def l60_32 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 13), (0, 2, 4, 15, 4)]

theorem o60_32 : Ok 32 8 l60_32 :=
  .cons k60_25 <| .cons k60_26 <| .nil

end VolumeGap.SmallRange
