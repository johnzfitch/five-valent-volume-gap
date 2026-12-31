/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: kernel evaluation, part 66.
-/
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

theorem k66_1 : block 33 8 0 24 1 32 7 = true := by decide +kernel
theorem k66_2 : block 33 8 0 25 2 25 3 = true := by decide +kernel
theorem k66_3 : block 33 8 0 25 2 28 2 = true := by decide +kernel
theorem k66_4 : block 33 8 0 25 2 30 2 = true := by decide +kernel
theorem k66_5 : block 33 8 0 25 2 32 2 = true := by decide +kernel
theorem k66_6 : block 33 8 0 25 2 34 5 = true := by decide +kernel
theorem k66_7 : block 33 8 0 27 1 27 6 = true := by decide +kernel
theorem k66_8 : block 33 8 0 27 1 33 6 = true := by decide +kernel
theorem k66_9 : block 33 8 0 28 2 28 3 = true := by decide +kernel
theorem k66_10 : block 33 8 0 28 2 31 3 = true := by decide +kernel
theorem k66_11 : block 33 8 0 28 2 34 5 = true := by decide +kernel
theorem k66_12 : block 33 8 0 30 3 30 4 = true := by decide +kernel
theorem k66_13 : block 33 8 0 30 3 34 5 = true := by decide +kernel
theorem k66_14 : block 33 8 0 33 6 33 6 = true := by decide +kernel
theorem k66_15 : block 33 8 1 2 8 2 30 = true := by decide +kernel
theorem k66_16 : block 33 8 1 2 8 32 7 = true := by decide +kernel
theorem k66_17 : block 33 8 1 10 4 10 19 = true := by decide +kernel
theorem k66_18 : block 33 8 1 10 4 29 10 = true := by decide +kernel
theorem k66_19 : block 33 8 1 14 3 14 11 = true := by decide +kernel
theorem k66_20 : block 33 8 1 14 3 25 4 = true := by decide +kernel
theorem k66_21 : block 33 8 1 14 3 29 10 = true := by decide +kernel
theorem k66_22 : block 33 8 1 17 2 17 7 = true := by decide +kernel
theorem k66_23 : block 33 8 1 17 2 24 4 = true := by decide +kernel
theorem k66_24 : block 33 8 1 17 2 28 11 = true := by decide +kernel
theorem k66_25 : block 33 8 1 19 2 19 5 = true := by decide +kernel

/-- The blocks of `S = 33` in this part. -/
def l66_33 : List (Nat × Nat × Nat × Nat × Nat) :=
  [(0, 24, 1, 32, 7), (0, 25, 2, 25, 3), (0, 25, 2, 28, 2), (0, 25, 2, 30, 2), (0, 25, 2, 32, 2), (0, 25, 2, 34, 5),
   (0, 27, 1, 27, 6), (0, 27, 1, 33, 6), (0, 28, 2, 28, 3), (0, 28, 2, 31, 3), (0, 28, 2, 34, 5), (0, 30, 3, 30, 4),
   (0, 30, 3, 34, 5), (0, 33, 6, 33, 6), (1, 2, 8, 2, 30), (1, 2, 8, 32, 7), (1, 10, 4, 10, 19), (1, 10, 4, 29, 10),
   (1, 14, 3, 14, 11), (1, 14, 3, 25, 4), (1, 14, 3, 29, 10), (1, 17, 2, 17, 7), (1, 17, 2, 24, 4),
   (1, 17, 2, 28, 11), (1, 19, 2, 19, 5)]

theorem o66_33 : Ok 33 8 l66_33 :=
  .cons k66_1 <| .cons k66_2 <| .cons k66_3 <| .cons k66_4 <| .cons k66_5 <| .cons k66_6 <| .cons k66_7 <|
  .cons k66_8 <| .cons k66_9 <| .cons k66_10 <| .cons k66_11 <| .cons k66_12 <| .cons k66_13 <| .cons k66_14 <|
  .cons k66_15 <| .cons k66_16 <| .cons k66_17 <| .cons k66_18 <| .cons k66_19 <| .cons k66_20 <| .cons k66_21 <|
  .cons k66_22 <| .cons k66_23 <| .cons k66_24 <| .cons k66_25 <| .nil

end VolumeGap.SmallRange
