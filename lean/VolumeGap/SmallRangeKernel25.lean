/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 25.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k25_1 : block 19 6 1 26 3 26 13 = true := by decide +kernel
theorem k25_2 : block 19 6 1 29 10 29 10 = true := by decide +kernel
theorem k25_3 : block 20 7 0 2 4 2 14 = true := by decide +kernel
theorem k25_4 : block 20 7 0 2 4 16 5 = true := by decide +kernel
theorem k25_5 : block 20 7 0 2 4 21 4 = true := by decide +kernel
theorem k25_6 : block 20 7 0 2 4 25 3 = true := by decide +kernel
theorem k25_7 : block 20 7 0 2 4 28 4 = true := by decide +kernel
theorem k25_8 : block 20 7 0 2 4 32 7 = true := by decide +kernel
theorem k25_9 : block 20 7 0 6 4 6 10 = true := by decide +kernel
theorem k25_10 : block 20 7 0 6 4 16 3 = true := by decide +kernel
theorem k25_11 : block 20 7 0 6 4 19 3 = true := by decide +kernel
theorem k25_12 : block 20 7 0 6 4 22 2 = true := by decide +kernel
theorem k25_13 : block 20 7 0 6 4 24 4 = true := by decide +kernel
theorem k25_14 : block 20 7 0 6 4 28 2 = true := by decide +kernel
theorem k25_15 : block 20 7 0 6 4 30 3 = true := by decide +kernel
theorem k25_16 : block 20 7 0 6 4 33 6 = true := by decide +kernel
theorem k25_17 : block 20 7 0 10 4 10 10 = true := by decide +kernel
theorem k25_18 : block 20 7 0 10 4 20 4 = true := by decide +kernel
theorem k25_19 : block 20 7 0 10 4 24 3 = true := by decide +kernel
theorem k25_20 : block 20 7 0 10 4 27 3 = true := by decide +kernel
theorem k25_21 : block 20 7 0 10 4 30 4 = true := by decide +kernel
theorem k25_22 : block 20 7 0 10 4 34 5 = true := by decide +kernel
theorem k25_23 : block 20 7 0 14 3 14 9 = true := by decide +kernel
theorem k25_24 : block 20 7 0 14 3 23 5 = true := by decide +kernel
theorem k25_25 : block 20 7 0 14 3 28 4 = true := by decide +kernel

/-- The blocks of `S = 19` in this part. -/
def l25_19 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(1, 26, 3, 26, 13), (1, 29, 10, 29, 10)]

theorem o25_19 : Ok 19 6 l25_19 :=
  .cons k25_1 <| .cons k25_2 <| .nil

/-- The blocks of `S = 20` in this part. -/
def l25_20 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 2, 4, 2, 14), (0, 2, 4, 16, 5), (0, 2, 4, 21, 4), (0, 2, 4, 25, 3), (0, 2, 4, 28, 4), (0, 2, 4, 32, 7),
   (0, 6, 4, 6, 10), (0, 6, 4, 16, 3), (0, 6, 4, 19, 3), (0, 6, 4, 22, 2), (0, 6, 4, 24, 4), (0, 6, 4, 28, 2),
   (0, 6, 4, 30, 3), (0, 6, 4, 33, 6), (0, 10, 4, 10, 10), (0, 10, 4, 20, 4), (0, 10, 4, 24, 3), (0, 10, 4, 27, 3),
   (0, 10, 4, 30, 4), (0, 10, 4, 34, 5), (0, 14, 3, 14, 9), (0, 14, 3, 23, 5), (0, 14, 3, 28, 4)]

theorem o25_20 : Ok 20 7 l25_20 :=
  .cons k25_3 <| .cons k25_4 <| .cons k25_5 <| .cons k25_6 <| .cons k25_7 <| .cons k25_8 <| .cons k25_9 <|
  .cons k25_10 <| .cons k25_11 <| .cons k25_12 <| .cons k25_13 <| .cons k25_14 <| .cons k25_15 <| .cons k25_16 <|
  .cons k25_17 <| .cons k25_18 <| .cons k25_19 <| .cons k25_20 <| .cons k25_21 <| .cons k25_22 <| .cons k25_23 <|
  .cons k25_24 <| .cons k25_25 <| .nil

end VolumeGap.SmallRange
