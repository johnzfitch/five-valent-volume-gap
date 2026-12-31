/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 15.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k15_1 : block 15 6 1 2 6 2 21 = true := by decide +kernel
theorem k15_2 : block 15 6 1 2 6 23 16 = true := by decide +kernel
theorem k15_3 : block 15 6 1 8 4 8 10 = true := by decide +kernel
theorem k15_4 : block 15 6 1 8 4 18 6 = true := by decide +kernel
theorem k15_5 : block 15 6 1 8 4 24 15 = true := by decide +kernel
theorem k15_6 : block 15 6 1 12 3 12 7 = true := by decide +kernel
theorem k15_7 : block 15 6 1 12 3 19 7 = true := by decide +kernel
theorem k15_8 : block 15 6 1 12 3 26 13 = true := by decide +kernel
theorem k15_9 : block 15 6 1 15 3 15 6 = true := by decide +kernel
theorem k15_10 : block 15 6 1 15 3 21 7 = true := by decide +kernel
theorem k15_11 : block 15 6 1 15 3 28 11 = true := by decide +kernel
theorem k15_12 : block 15 6 1 18 3 18 7 = true := by decide +kernel
theorem k15_13 : block 15 6 1 18 3 25 14 = true := by decide +kernel
theorem k15_14 : block 15 6 1 21 4 21 6 = true := by decide +kernel
theorem k15_15 : block 15 6 1 21 4 27 12 = true := by decide +kernel
theorem k15_16 : block 15 6 1 25 4 25 14 = true := by decide +kernel
theorem k15_17 : block 15 6 1 29 10 29 10 = true := by decide +kernel
theorem k15_18 : block 16 6 0 2 5 2 19 = true := by decide +kernel
theorem k15_19 : block 16 6 0 2 5 21 7 = true := by decide +kernel

/-- The blocks of `S = 15` in this part. -/
def l15_15 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 2, 6, 2, 21), (1, 2, 6, 23, 16), (1, 8, 4, 8, 10), (1, 8, 4, 18, 6), (1, 8, 4, 24, 15), (1, 12, 3, 12, 7),
   (1, 12, 3, 19, 7), (1, 12, 3, 26, 13), (1, 15, 3, 15, 6), (1, 15, 3, 21, 7), (1, 15, 3, 28, 11),
   (1, 18, 3, 18, 7), (1, 18, 3, 25, 14), (1, 21, 4, 21, 6), (1, 21, 4, 27, 12), (1, 25, 4, 25, 14),
   (1, 29, 10, 29, 10)]

theorem o15_15 : Ok 15 6 l15_15 :=
  .cons k15_1 <| .cons k15_2 <| .cons k15_3 <| .cons k15_4 <| .cons k15_5 <| .cons k15_6 <| .cons k15_7 <|
  .cons k15_8 <| .cons k15_9 <| .cons k15_10 <| .cons k15_11 <| .cons k15_12 <| .cons k15_13 <| .cons k15_14 <|
  .cons k15_15 <| .cons k15_16 <| .cons k15_17 <| .nil

/-- The blocks of `S = 16` in this part. -/
def l15_16 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 5, 2, 19), (0, 2, 5, 21, 7)]

theorem o15_16 : Ok 16 6 l15_16 :=
  .cons k15_18 <| .cons k15_19 <| .nil

end VolumeGap.SmallRange
