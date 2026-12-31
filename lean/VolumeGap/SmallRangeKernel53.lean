/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 53.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k53_1 : block 29 8 0 25 2 32 3 = true := by decide +kernel
theorem k53_2 : block 29 8 0 25 2 35 4 = true := by decide +kernel
theorem k53_3 : block 29 8 0 27 2 27 4 = true := by decide +kernel
theorem k53_4 : block 29 8 0 27 2 31 3 = true := by decide +kernel
theorem k53_5 : block 29 8 0 27 2 34 5 = true := by decide +kernel
theorem k53_6 : block 29 8 0 29 2 29 5 = true := by decide +kernel
theorem k53_7 : block 29 8 0 29 2 34 5 = true := by decide +kernel
theorem k53_8 : block 29 8 0 31 2 31 8 = true := by decide +kernel
theorem k53_9 : block 29 8 0 33 6 33 6 = true := by decide +kernel
theorem k53_10 : block 29 8 1 2 6 2 29 = true := by decide +kernel
theorem k53_11 : block 29 8 1 2 6 31 8 = true := by decide +kernel
theorem k53_12 : block 29 8 1 8 4 8 20 = true := by decide +kernel
theorem k53_13 : block 29 8 1 8 4 28 11 = true := by decide +kernel
theorem k53_14 : block 29 8 1 12 3 12 12 = true := by decide +kernel
theorem k53_15 : block 29 8 1 12 3 24 5 = true := by decide +kernel
theorem k53_16 : block 29 8 1 12 3 29 10 = true := by decide +kernel
theorem k53_17 : block 29 8 1 15 3 15 6 = true := by decide +kernel
theorem k53_18 : block 29 8 1 15 3 21 3 = true := by decide +kernel
theorem k53_19 : block 29 8 1 15 3 24 3 = true := by decide +kernel
theorem k53_20 : block 29 8 1 15 3 27 5 = true := by decide +kernel
theorem k53_21 : block 29 8 1 15 3 32 7 = true := by decide +kernel
theorem k53_22 : block 29 8 1 18 2 18 5 = true := by decide +kernel
theorem k53_23 : block 29 8 1 18 2 23 4 = true := by decide +kernel
theorem k53_24 : block 29 8 1 18 2 27 12 = true := by decide +kernel
theorem k53_25 : block 29 8 1 20 2 20 4 = true := by decide +kernel

/-- The blocks of `S = 29` in this part. -/
def l53_29 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 25, 2, 32, 3), (0, 25, 2, 35, 4), (0, 27, 2, 27, 4), (0, 27, 2, 31, 3), (0, 27, 2, 34, 5), (0, 29, 2, 29, 5),
   (0, 29, 2, 34, 5), (0, 31, 2, 31, 8), (0, 33, 6, 33, 6), (1, 2, 6, 2, 29), (1, 2, 6, 31, 8), (1, 8, 4, 8, 20),
   (1, 8, 4, 28, 11), (1, 12, 3, 12, 12), (1, 12, 3, 24, 5), (1, 12, 3, 29, 10), (1, 15, 3, 15, 6),
   (1, 15, 3, 21, 3), (1, 15, 3, 24, 3), (1, 15, 3, 27, 5), (1, 15, 3, 32, 7), (1, 18, 2, 18, 5), (1, 18, 2, 23, 4),
   (1, 18, 2, 27, 12), (1, 20, 2, 20, 4)]

theorem o53_29 : Ok 29 8 l53_29 :=
  .cons k53_1 <| .cons k53_2 <| .cons k53_3 <| .cons k53_4 <| .cons k53_5 <| .cons k53_6 <| .cons k53_7 <|
  .cons k53_8 <| .cons k53_9 <| .cons k53_10 <| .cons k53_11 <| .cons k53_12 <| .cons k53_13 <| .cons k53_14 <|
  .cons k53_15 <| .cons k53_16 <| .cons k53_17 <| .cons k53_18 <| .cons k53_19 <| .cons k53_20 <| .cons k53_21 <|
  .cons k53_22 <| .cons k53_23 <| .cons k53_24 <| .cons k53_25 <| .nil

end VolumeGap.SmallRange
