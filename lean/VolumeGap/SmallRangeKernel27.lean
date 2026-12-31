/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 27.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k27_1 : block 21 7 0 7 3 21 3 = true := by decide +kernel
theorem k27_2 : block 21 7 0 7 3 24 2 = true := by decide +kernel
theorem k27_3 : block 21 7 0 7 3 26 1 = true := by decide +kernel
theorem k27_4 : block 21 7 0 7 3 27 1 = true := by decide +kernel
theorem k27_5 : block 21 7 0 7 3 28 2 = true := by decide +kernel
theorem k27_6 : block 21 7 0 7 3 30 3 = true := by decide +kernel
theorem k27_7 : block 21 7 0 7 3 33 6 = true := by decide +kernel
theorem k27_8 : block 21 7 0 10 2 10 9 = true := by decide +kernel
theorem k27_9 : block 21 7 0 10 2 19 4 = true := by decide +kernel
theorem k27_10 : block 21 7 0 10 2 23 3 = true := by decide +kernel
theorem k27_11 : block 21 7 0 10 2 26 3 = true := by decide +kernel
theorem k27_12 : block 21 7 0 10 2 29 4 = true := by decide +kernel
theorem k27_13 : block 21 7 0 10 2 33 6 = true := by decide +kernel
theorem k27_14 : block 21 7 0 12 2 12 6 = true := by decide +kernel
theorem k27_15 : block 21 7 0 12 2 18 3 = true := by decide +kernel
theorem k27_16 : block 21 7 0 12 2 21 3 = true := by decide +kernel
theorem k27_17 : block 21 7 0 12 2 24 3 = true := by decide +kernel
theorem k27_18 : block 21 7 0 12 2 27 3 = true := by decide +kernel
theorem k27_19 : block 21 7 0 12 2 30 3 = true := by decide +kernel
theorem k27_20 : block 21 7 0 12 2 33 6 = true := by decide +kernel
theorem k27_21 : block 21 7 0 14 2 14 5 = true := by decide +kernel
theorem k27_22 : block 21 7 0 14 2 19 3 = true := by decide +kernel
theorem k27_23 : block 21 7 0 14 2 22 2 = true := by decide +kernel
theorem k27_24 : block 21 7 0 14 2 24 2 = true := by decide +kernel
theorem k27_25 : block 21 7 0 14 2 26 2 = true := by decide +kernel
theorem k27_26 : block 21 7 0 14 2 28 2 = true := by decide +kernel

/-- The blocks of `S = 21` in this part. -/
def l27_21 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 7, 3, 21, 3), (0, 7, 3, 24, 2), (0, 7, 3, 26, 1), (0, 7, 3, 27, 1), (0, 7, 3, 28, 2), (0, 7, 3, 30, 3),
   (0, 7, 3, 33, 6), (0, 10, 2, 10, 9), (0, 10, 2, 19, 4), (0, 10, 2, 23, 3), (0, 10, 2, 26, 3), (0, 10, 2, 29, 4),
   (0, 10, 2, 33, 6), (0, 12, 2, 12, 6), (0, 12, 2, 18, 3), (0, 12, 2, 21, 3), (0, 12, 2, 24, 3), (0, 12, 2, 27, 3),
   (0, 12, 2, 30, 3), (0, 12, 2, 33, 6), (0, 14, 2, 14, 5), (0, 14, 2, 19, 3), (0, 14, 2, 22, 2), (0, 14, 2, 24, 2),
   (0, 14, 2, 26, 2), (0, 14, 2, 28, 2)]

theorem o27_21 : Ok 21 7 l27_21 :=
  .cons k27_1 <| .cons k27_2 <| .cons k27_3 <| .cons k27_4 <| .cons k27_5 <| .cons k27_6 <| .cons k27_7 <|
  .cons k27_8 <| .cons k27_9 <| .cons k27_10 <| .cons k27_11 <| .cons k27_12 <| .cons k27_13 <| .cons k27_14 <|
  .cons k27_15 <| .cons k27_16 <| .cons k27_17 <| .cons k27_18 <| .cons k27_19 <| .cons k27_20 <| .cons k27_21 <|
  .cons k27_22 <| .cons k27_23 <| .cons k27_24 <| .cons k27_25 <| .cons k27_26 <| .nil

end VolumeGap.SmallRange
