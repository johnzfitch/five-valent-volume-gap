/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 24.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k24_1 : block 19 6 0 27 2 33 6 = true := by decide +kernel
theorem k24_2 : block 19 6 0 29 2 29 10 = true := by decide +kernel
theorem k24_3 : block 19 6 0 31 8 31 8 = true := by decide +kernel
theorem k24_4 : block 19 6 1 2 8 2 19 = true := by decide +kernel
theorem k24_5 : block 19 6 1 2 8 21 2 = true := by decide +kernel
theorem k24_6 : block 19 6 1 2 8 23 3 = true := by decide +kernel
theorem k24_7 : block 19 6 1 2 8 26 3 = true := by decide +kernel
theorem k24_8 : block 19 6 1 2 8 29 10 = true := by decide +kernel
theorem k24_9 : block 19 6 1 10 4 10 8 = true := by decide +kernel
theorem k24_10 : block 19 6 1 10 4 18 4 = true := by decide +kernel
theorem k24_11 : block 19 6 1 10 4 22 4 = true := by decide +kernel
theorem k24_12 : block 19 6 1 10 4 26 13 = true := by decide +kernel
theorem k24_13 : block 19 6 1 14 3 14 5 = true := by decide +kernel
theorem k24_14 : block 19 6 1 14 3 19 4 = true := by decide +kernel
theorem k24_15 : block 19 6 1 14 3 23 6 = true := by decide +kernel
theorem k24_16 : block 19 6 1 14 3 29 10 = true := by decide +kernel
theorem k24_17 : block 19 6 1 17 4 17 4 = true := by decide +kernel
theorem k24_18 : block 19 6 1 17 4 21 3 = true := by decide +kernel
theorem k24_19 : block 19 6 1 17 4 24 4 = true := by decide +kernel
theorem k24_20 : block 19 6 1 17 4 28 11 = true := by decide +kernel
theorem k24_21 : block 19 6 1 21 5 21 5 = true := by decide +kernel
theorem k24_22 : block 19 6 1 21 5 26 3 = true := by decide +kernel
theorem k24_23 : block 19 6 1 21 5 29 10 = true := by decide +kernel

/-- The blocks of `S = 19` in this part. -/
def l24_19 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 27, 2, 33, 6), (0, 29, 2, 29, 10), (0, 31, 8, 31, 8), (1, 2, 8, 2, 19), (1, 2, 8, 21, 2), (1, 2, 8, 23, 3),
   (1, 2, 8, 26, 3), (1, 2, 8, 29, 10), (1, 10, 4, 10, 8), (1, 10, 4, 18, 4), (1, 10, 4, 22, 4), (1, 10, 4, 26, 13),
   (1, 14, 3, 14, 5), (1, 14, 3, 19, 4), (1, 14, 3, 23, 6), (1, 14, 3, 29, 10), (1, 17, 4, 17, 4),
   (1, 17, 4, 21, 3), (1, 17, 4, 24, 4), (1, 17, 4, 28, 11), (1, 21, 5, 21, 5), (1, 21, 5, 26, 3),
   (1, 21, 5, 29, 10)]

theorem o24_19 : Ok 19 6 l24_19 :=
  .cons k24_1 <| .cons k24_2 <| .cons k24_3 <| .cons k24_4 <| .cons k24_5 <| .cons k24_6 <| .cons k24_7 <|
  .cons k24_8 <| .cons k24_9 <| .cons k24_10 <| .cons k24_11 <| .cons k24_12 <| .cons k24_13 <| .cons k24_14 <|
  .cons k24_15 <| .cons k24_16 <| .cons k24_17 <| .cons k24_18 <| .cons k24_19 <| .cons k24_20 <| .cons k24_21 <|
  .cons k24_22 <| .cons k24_23 <| .nil

end VolumeGap.SmallRange
